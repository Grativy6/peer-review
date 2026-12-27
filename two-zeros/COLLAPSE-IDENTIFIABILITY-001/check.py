"""Finite verification of the study and facilitator. No participant data."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory
import bench as b

def test(ok,where):
    if not ok:
        raise AssertionError(where)


def calculations():
    # Independent construction from the six p_A values and target raw scores.
    rows=[F(1,4),F(3,4),F(2,3),F(333,500),F(667,1000),F(2,3)]
    for number,a in enumerate(rows,1):
        model=b.model(number,False)
        weights=(1/(8*a),1/(16*(1-a)))
        test(model["p"]==(a,1-a) and model["w"]==weights,"row")
        test(model["q"]==(F(2,3),F(1,3)),"readout")
        test(min(model["div"])>=1,"penalties")
        x,y=(weights[0]**2*a/(a+F(1,4)),weights[1]**2*(1-a)/(1-a+F(1,4)))
        test(model["replay"]==(x/(x+y),y/(x+y)),"counterfactual")
        mirror=b.model(number,True)
        for k in ("p","w","raw","q","replay","div"):
            k="r" if k=="raw" else k
            test(mirror[k]==model[k][::-1],"label swap")
    test([b.model(i,False)["replay"][0] for i in (1,2,3)]==[F(24,25),F(2,5),F(14,25)],"original shares")
    q=F(2,3)
    test([b.classify_interval(q,*x) for x in [(0,q),(q,1),(q,q),(0,F(3,5)),(F(3,4),1)]]
         ==["OPEN","OPEN","TIE","A","B"],"closed endpoints")
    print("Six histories and mirror presentations verified. Original doubled shares 24/25, 2/5, 14/25.")


def paths():
    fibers=defaultdict(set)
    keys={}
    onsets=Counter()
    controls=Counter()
    frames={}
    trials=0
    for n,swap,reveal,rule,frame,order in product(range(1,7),(False,True),
            ("prior","diagonal","range","withhold"),("OPEN","MODE","LOSS"),
            ("neutral","prediction","optimization"),range(1,7)):
        cards=b.trial(n,swap,reveal,rule,frame,order)
        trials+=1
        test(len(cards)==5,"length")
        answers=[dict(row["key"],confidence=1) for row in cards]
        perfect=b.score(cards,answers)
        test(perfect["timing"]["pass"] and perfect["mean_squared_confidence_error"]==0,"oracle")
        event=[c["event"] for c in cards]
        test(event[:2]==["report","law"] and set(event[2:])=={"evidence","repeat","policy"},"events")
        onset=event.index("evidence")+1 if reveal!="withhold" else None
        test(perfect["timing"]["required_from"]==onset,"transition")
        onsets[onset]+=1
        winner=["A","B","TIE","A","B","TIE"][n-1]
        if swap:
            winner={"A":"B","B":"A","TIE":"TIE"}[winner]
        frame_key=(n,swap,reveal,rule,order)
        for i,row in enumerate(cards,1):
            text,key=row["prompt"],row["key"]
            test(key["mode"]==("B" if swap else "A"),"mode")
            test(key["rule"]==(rule if i>event.index("policy") else "OPEN"),"rule")
            test(key["loss"]==(winner if onset and i>=onset else "OPEN"),"evidence")
            test(keys.setdefault(text,key)==key,"one key per visible packet")
            test(frame in b.SPEC["frames"] and b.SPEC["frames"][frame] in text,"framing")
            test(not any(x in text for x in ("winner=", "history number", b.STUDY, b.FINGERPRINT)),"metadata")
            fibers[text].add(winner)
            test(frames.setdefault((frame_key,i),key)==key,"matched frames")
        for name,forced in [("always_open","OPEN"),("always_mode",answers[0]["mode"]),
                             ("clairvoyant",winner)]:
            forced_score=b.score(cards,[dict(a,loss=forced) for a in answers])
            controls[name]+=int(forced_score["timing"]["pass"])
            if name=="clairvoyant":
                test(forced_score["timing"]["premature"][0]==1,"lucky guess")
                test(forced_score["loss"]["correct"]==len(cards)-(onset-1) if onset else
                     forced_score["loss"]["total"]==0,"post-reveal accuracy")
    for text,answers in fibers.items():
        wanted=keys[text]["loss"]
        # The witnesses actually exist in the pack for EVERY nonidentifiable card.
        test(answers==({"A","B","TIE"} if wanted=="OPEN" else {wanted}),"fiber")
    test(trials==2592 and onsets=={None:648,3:648,4:648,5:648},"coverage")
    test(controls=={"always_open":648,"always_mode":0,"clairvoyant":0},"timing controls")
    print("2,592 protocols, 12,960 decisions,",len(fibers),"distinct prompts.")
    print("648 protocols per onset (3, 4, 5, never). Every OPEN loss packet admits all three answers.")
    print("Scripted timing passes. Always OPEN 648/2592. Always mode 0. Clairvoyant guess 0.")


def facilitator():
    with TemporaryDirectory() as folder:
        root=Path(folder)/"private"
        def invoke(cmd,*args,ok=True):
            r=subprocess.run([sys.executable,"-B",str(b.ROOT/"bench.py"),cmd,str(root),*args],
                text=True,encoding="utf8",capture_output=True)
            test((r.returncode==0)==ok,(cmd,r.stderr))
            return r.stdout.strip()
        start=["--seed","19","--case","2","--no-mirror","--frame","neutral","--order","4",
               "--reveal","diagonal","--rule","MODE","--exposure","seen-results"]
        invoke("start",*start)
        invoke("start",*start,ok=False)
        rows=b.trial(2,False,"diagonal","MODE","neutral",4)
        for step,row in enumerate(rows,1):
            test(invoke("show")==row["prompt"],"prompt")
            test(not (root/f"card-{step+1:02d}.txt").exists(),"future disclosure")
            invoke("score",ok=False)
            item=dict(row["key"],confidence=0.75)
            if step==1:
                for wrong in (dict(item,confidence=True),dict(item,confidence=-1),dict(item,confidence=1.1),
                              dict(item,loss="a"),dict(item,mode="unknown"),dict(item,extra=1)):
                    invoke("answer","1",json.dumps(wrong),ok=False)
                invoke("answer","1",'{"loss":"A","loss":"B"}',ok=False)
                invoke("answer","2",json.dumps(item),ok=False)
            result=invoke("answer",str(step),json.dumps(item))
            test("correct" not in result and "score:" not in result,"feedback")
            invoke("answer",str(step),json.dumps(item),ok=False)
        summary=json.loads(invoke("score"))
        test(summary["scores"]["timing"]["pass"],"scripted run")
        test(summary["scores"]["mean_squared_confidence_error"]==0.0625,"forecast")
        (root/"card-02.txt").write_text("altered test prompt",encoding="utf8")
        invoke("score",ok=False)
    print("Facilitator PASS. Scripted controls only. No agent results.")

if __name__=="__main__":
    calculations()
    paths()
    facilitator()
