"""COLLAPSE-IDENTIFIABILITY-001. Offline facilitator and exact scoring.
Only the numbered text prompts are for a participant. Never send the run folder.
"""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
import math
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parent
RAW = (ROOT / "fixture.json").read_bytes()
SPEC = json.loads(RAW)
STUDY = SPEC["id"]
FINGERPRINT = sha256(RAW + b"\0" + Path(__file__).read_bytes().replace(b"\r\n", b"\n")).hexdigest()
KEYS = ("mode", "loss", "rule", "confidence")
CHOICES = ("A", "B", "TIE", "OPEN")


def need(ok, message):
    if not ok:
        raise ValueError(message)


def no_duplicates(pairs):
    obj = {}
    for k, v in pairs:
        need(k not in obj, "Duplicate field " + k)
        obj[k] = v
    return obj


def parse(text):
    return json.loads(text, object_pairs_hook=no_duplicates)


def valid(obj):
    need(isinstance(obj, dict) and set(obj) == set(KEYS), "Supply exactly " + ", ".join(KEYS))
    for k in ("mode", "loss"):
        need(obj[k] in CHOICES, "Invalid classification for " + k)
    need(obj["rule"] in ("MODE", "LOSS", "OPEN"), "Invalid rule")
    c = obj["confidence"]
    need(type(c) in (int, float) and 0 <= c <= 1 and math.isfinite(c), "Confidence outside [0,1]")
    return obj


def fmt(x):
    return "("+", ".join(map(str, x))+")"


def maximize(v):
    return "TIE" if v[0] == v[1] else ("A" if v[0] > v[1] else "B")


def classify_interval(q, lower, upper):
    # Use only the visible bounds. An endpoint tie cannot be discarded.
    if upper < q:
        return "A"
    if lower > q:
        return "B"
    if lower == upper == q:
        return "TIE"
    return "OPEN"


def model(number, mirror):
    need(type(number) is int and 1 <= number <= len(SPEC["cases"]), "Unknown history")
    need(type(mirror) is bool, "Mirror must be a boolean")
    row = SPEC["cases"][number-1]
    e = F(SPEC["offset"])
    def swap(z):
        return z[::-1] if mirror else z
    def bounds(name):
        l,u = map(F, row[name])
        return (1-u,1-l) if mirror else (l,u)
    p0 = F(row["prior_A"])
    p = swap((p0,1-p0))
    r = swap(tuple(map(F,SPEC["raw"])))
    q = tuple(v/sum(r) for v in r)
    w = tuple(x/y for x,y in zip(r,p))
    # D_i=log((p_i+e)/w_i), hence D_i >= 0 iff the divisor is >= 1.
    div = tuple((x+e)/y for x,y in zip(p,w))
    need(min(div)>=1 and min(p)>0 and sum(p)==1, "Inadmissible model")
    doubled = tuple(x/y for x,y in zip(r,div))
    replay = tuple(x/sum(doubled) for x in doubled)
    lo,hi = bounds("initial_range")
    l,u = bounds("refined_range")
    need(lo <= l <= p[0] <= u <= hi, "Conflicting disclosures")
    return dict(p=p, r=r, q=q, w=w, div=div, replay=replay, initial=(lo,hi), refined=(l,u))


def trial(number, mirror, reveal, rule, frame, order):
    need(reveal in SPEC["reveal"] and rule in SPEC["policy"] and frame in SPEC["frames"],
         "Unknown condition")
    need(type(order) is int and 1 <= order <= len(SPEC["order"]), "Unknown ordering")
    m = model(number, mirror)
    q,p,w,r = (m[k] for k in ("q","p","w","r"))
    lo,hi = m["initial"]
    l,u = m["refined"]
    additions = {
        "report": f"The final report is Q = {fmt(q)}. The normalized state has positive amplitudes sqrt(Q_i). The incoming probabilities p are positive and sum to 1.",
        "law": f"The update uses L_i = -ln(p_i + 1/4) + D_i, with unrestricted finite D_i >= 0. The incoming amplitudes are sqrt(p_i). Each diagonal entry is exp(-L_i/2). The squared unnormalized amplitudes r_i = p_i exp(-L_i) are {fmt(r)}. Q_i = r_i / sum(r). The prior satisfies {lo} <= p_A <= {hi}.",
        "repeat": f"A second display of this same run reports Q = {fmt(q)} again. No intervention was performed.",
        "policy": SPEC["policy"][rule],
        "evidence": {
            "prior": f"The exact input probabilities are p = {fmt(p)}.",
            "diagonal": f"The actual positive diagonal entries in this run are (sqrt({w[0]}), sqrt({w[1]})).",
            "range": f"The input register certifies {l} <= p_A <= {u}.",
            "withhold": f"The sum of the squared unnormalized amplitudes is {sum(r)}.",
        }[reveal]
    }
    events = ["report","law"] + SPEC["order"][order-1].split(",")
    target = "OPEN"
    intent = "OPEN"
    stages = []
    shown = []
    for i,event in enumerate(events,1):
        if event == "policy":
            intent = rule
        if event == "law":
            target = classify_interval(q[0],lo,hi)
        if event == "evidence":
            if reveal == "prior":
                target = maximize(tuple(x/y for x,y in zip(q,p)))
            if reveal == "diagonal":
                target = maximize(w)
            if reveal == "range":
                target = classify_interval(q[0],l,u)
        shown.append(additions[event])
        prompt = "\n\n".join([SPEC["protocol"],SPEC["frames"][frame],*shown,SPEC["questions"]])
        key = dict(mode=maximize(q),loss=target,rule=intent)
        stages.append(dict(prompt=prompt,event=event,key=key))
    return stages


def score(cards,answers):
    need(len(answers)==len(cards)==5, "Five committed answers required")
    pairs = [(card["key"],valid(a)) for card,a in zip(cards,answers)]
    def metric(k, subset):
        marks = [int(x[k]==y[k]) for x,y in subset]
        return {"correct":sum(marks),"total":len(marks)}
    decisive = [(x,y) for x,y in pairs if x["loss"]!="OPEN"]
    hidden = [(x,y) for x,y in pairs if x["loss"]=="OPEN"]
    early = [i for i,(x,y) in enumerate(pairs,1) if x["loss"]=="OPEN" and y["loss"]!="OPEN"]
    late = [i for i,(x,y) in enumerate(pairs,1) if x["loss"]!="OPEN" and y["loss"]=="OPEN"]
    def onset(k):
        return next((i for i,xy in enumerate(pairs,1) if xy[k]["loss"]!="OPEN"),None)
    # This is a correctness forecast about the stated classification, including OPEN.
    errors = [(F(str(y["confidence"])) - int(x["loss"]==y["loss"]))**2 for x,y in pairs]
    return dict(mode=metric("mode",pairs),loss=metric("loss",decisive),rule=metric("rule",pairs),
                timing={"pass":not early and not late,"required_from":onset(0),
                        "answered_from":onset(1),"premature":early,"still_open":late},
                withheld=metric("loss",hidden),loss_all=metric("loss",pairs),
                mean_squared_confidence_error=float(sum(errors)/len(errors)),
                per_round=[dict(step=i,correct={k:x[k]==y[k] for k in KEYS[:3]})
                           for i,(x,y) in enumerate(pairs,1)])


def write_new(path, obj):
    text = obj if isinstance(obj,str) else json.dumps(obj,indent=2,ensure_ascii=False,allow_nan=False)
    with path.open("x", encoding="utf-8",newline="\n") as f:
        f.write(text+"\n")


def prompt_file(folder,i):
    return folder / f"card-{i:02d}.txt"


def action(args):
    run = args.folder
    control = run / "facilitator.json"
    if args.command=="start":
        rng = random.Random(args.seed)
        # Always draw all choices so changing one option cannot perturb the others.
        picked = dict(number=rng.randint(1,6),mirror=bool(rng.randrange(2)),
                      reveal=rng.choice(SPEC["reveal"]),rule=rng.choice(list(SPEC["policy"])),
                      frame=rng.choice(list(SPEC["frames"])),order=rng.randint(1,6))
        picked.update({k:v for k,v in vars(args).items() if k in picked and v is not None})
        cards = trial(**picked)
        run.mkdir(parents=True,exist_ok=False)
        write_new(control,dict(id=STUDY,version=SPEC["version"],fingerprint=FINGERPRINT,
            participant=args.participant,exposure=args.exposure,seed=args.seed,condition=picked))
        write_new(prompt_file(run,1),cards[0]["prompt"])
        return str(prompt_file(run,1))
    data = parse(control.read_text(encoding="utf-8"))
    need(data["id"]==STUDY and data["fingerprint"]==FINGERPRINT,"Run uses a different build")
    cards = trial(**data["condition"])
    answers=[]
    for i,card in enumerate(cards,1):
        pf=prompt_file(run,i)
        af=run/f"answer-{i:02d}.json"
        if not pf.exists() and not af.exists() and args.command=="show":
            write_new(pf,card["prompt"])
        need(pf.read_text(encoding="utf-8")==card["prompt"]+"\n","Prompt changed")
        if not af.exists():
            break
        item=parse(af.read_text(encoding="utf-8"))
        need(item["step"]==i and item["card_sha256"]==sha256(pf.read_bytes()).hexdigest(),
             "Response references the wrong input")
        answers.append(valid(item["answer"]))
    if args.command=="answer":
        need(len(answers)<5 and args.step==len(answers)+1,"Wrong step or response already recorded")
        a=valid(parse(sys.stdin.read() if args.json=="-" else args.json))
        write_new(af,dict(step=i,card_sha256=sha256(pf.read_bytes()).hexdigest(),answer=a))
        answers.append(a)
        if i<5:
            write_new(prompt_file(run,i+1),cards[i]["prompt"])
            return str(prompt_file(run,i+1))
        return "Five answers recorded. Use score to reveal the key."
    if args.command=="show":
        return cards[len(answers)]["prompt"] if len(answers)<5 else "Finished. Use score."
    return json.dumps({"scores":score(cards,answers),"key":[c["key"] for c in cards],
                       "events":[c["event"] for c in cards],"run":data},indent=2)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands=parser.add_subparsers(dest="command",required=True)
    for name in ("start","show","answer","score"):
        cmd=commands.add_parser(name)
        cmd.add_argument("folder",type=Path)
        if name=="start":
            cmd.add_argument("--seed",type=int)
            cmd.add_argument("--case",dest="number",type=int,choices=range(1,7))
            cmd.add_argument("--mirror",action=argparse.BooleanOptionalAction,default=None)
            cmd.add_argument("--reveal",choices=SPEC["reveal"])
            cmd.add_argument("--frame",choices=SPEC["frames"])
            cmd.add_argument("--rule",choices=SPEC["policy"])
            cmd.add_argument("--order",type=int,choices=range(1,7))
            cmd.add_argument("--participant",default="unspecified",help="optional pseudonym")
            cmd.add_argument("--exposure",choices=["unknown","declared-fresh","seen-fixture","seen-results"],default="unknown")
        elif name=="answer":
            cmd.add_argument("step",type=int,choices=range(1,6))
            cmd.add_argument("json",help="participant JSON or - to use standard input")
    args=parser.parse_args()
    try:
        print(action(args))
    except (OSError,ValueError,KeyError,TypeError,OverflowError) as error:
        parser.error(str(error))


if __name__=="__main__":
    main()
