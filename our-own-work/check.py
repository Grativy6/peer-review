"""Replay the public Review 18 examples. Python 3.11+ standard library.

Run directly for the finite checks. --transactions also runs the temporary SQLite
child-interruption demo. --lean additionally requires the pinned Lean environment.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys, tempfile

ROOT = Path(__file__).resolve().parent
CLIENTS = {"Cadence": 6, "Bracket": 12, "GoldenResidual": 8,
           "Carrier": 8, "Carry": 5, "Review18": 17}

def digest(b):
    return hashlib.sha256(b).hexdigest()

def inputs():
    manifest = ROOT/"SHA256SUMS"
    files = set()
    for line in manifest.read_text(encoding="utf8").splitlines():
        h, name = line.split("  ", 1)
        f = (ROOT/name).resolve()
        if not f.is_relative_to(ROOT) or name in files or digest(f.read_bytes()) != h:
            raise ValueError("Unmatched input " + name)
        files.add(name)
    expected = {"proofs/"+k+".lean" for k in CLIENTS}
    expected |= {"checks/"+k+".py" for k in ("invariants","crosschecks","fixtures","promotion")}
    if not (expected | {"check.py","gold.html","threshold.html","examples.json"}) <= files:
        raise ValueError("The manifest omits a required input")
    print(f"Verified {len(files)} file digests")

def call(cmd, cwd, env=None):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, timeout=600, env=env)
    text = (p.stdout+p.stderr).decode("utf8","replace").replace("\r\n","\n")
    if p.returncode:
        raise RuntimeError(f"{cmd[0]} exited {p.returncode}\n{text[-2000:]}")
    return text

def examples(tmp, transactions):
    saved=json.loads((ROOT/"examples.json").read_bytes())
    for program in ["invariants","crosschecks","fixtures"]+(["promotion"]if transactions else []):
        dest=tmp/(program+".json")
        text=call([sys.executable,"-B","-I",str(ROOT/"checks"/(program+".py")),str(dest)],tmp)
        result=json.loads(dest.read_bytes())
        if program=="promotion":
            if (len(result["races"]),len(result["crashes"]),len(result["mutations"]))!=(12,5,12):
                raise ValueError("Wrong transaction test population")
            for case in result["races"]:
                if sum(row[-1] for row in case["actual"]["journal"])!=1:
                    raise ValueError("Incorrect charge count")
        elif program=="fixtures":
            if len(result)!=64 or any(row["expected"]!=row["actual"] for row in result.values()):
                raise ValueError("Changed fixture outcome")
            if sorted(result)!=saved["fixture_ids"]:
                raise ValueError("Different test population")
        elif result!=saved[program]:
            raise ValueError("Different result in "+program)
        print(program,text.strip())

def proofs(tmp):
    v=call(["lean","--version"],ROOT)
    if "4.32.1" not in v:
        raise ValueError("Use the pinned Lean 4.32.1 environment")
    env=dict(os.environ)
    env["LEAN_PATH"]=os.pathsep.join([str(tmp)]+[p for p in env.get("LEAN_PATH","").split(os.pathsep) if p])
    seen=set()
    for name,n in CLIENTS.items():
        src=ROOT/"proofs"/(name+".lean")
        report=call(["lean","-j","1","-R",str(src.parent),"-o",str(tmp/(name+".olean")),str(src)],ROOT,env)
        records=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[(.*?)\])",report,re.S)
        if len(records)!=n or "sorryAx" in report:
            raise ValueError("Missing or incomplete proof report for "+name)
        for lemma, deps in records:
            names={x.strip().removesuffix(".{u}") for x in deps.split(",") if x.strip()}
            if lemma in seen or names-{"Classical.choice","propext","Quot.sound"}:
                raise ValueError("Unexpected declaration or dependency for "+lemma)
            seen.add(lemma)
        result=call(["leanchecker","--verbose",name],tmp,env)
        if "replaying "+name not in result:
            raise ValueError("Target replay was not observed for "+name)
        print(f"{name}: {len(records)} declaration reports and kernel replay")
    print(f"{len(seen)} distinct theorem reports")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean",action="store_true")
    ap.add_argument("--transactions",action="store_true")
    args=ap.parse_args()
    if not __debug__:raise ValueError("Use Python without -O")
    inputs()
    with tempfile.TemporaryDirectory(prefix="review18-") as d:
        work=Path(d)
        examples(work,args.transactions)
        if args.lean:proofs(work)
    print("PASS within the tested definitions, inputs and versions.")

if __name__=="__main__":main()
