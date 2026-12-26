#!/usr/bin/env python3
"""Rebuild the word-model certificates in a temporary directory.

Run from the root of the indicated Mathlib project:
    lake env python3 -B /absolute/path/to/four-tours/replay.py
Use --second /absolute/path/to/lean4lean for the additional kernel.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
GROUPS = (
    ("FourTours", "SharpDistance", "FiveBins", "Panels"),
    ("Pivots", "PoolBound"),
    ("WidthThree", "Visibility"),
)


def run(args, env):
    print("Running", *args, flush=True)
    p = subprocess.run(args, cwd=ROOT, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(p.stdout, end="", flush=True)
    p.check_returncode()
    return p.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--second", type=Path, help="Lean4Lean executable")
    args = parser.parse_args()
    paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    names = [m for group in GROUPS for m in group]
    for path in paths:
        if any((Path(path)/(m+".olean")).exists() for m in names):
            raise SystemExit("Existing certificate on LEAN_PATH: "+path)
    with TemporaryDirectory(prefix="four-tours-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([*paths,tmp]), LEAN_NUM_THREADS="1")
        if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in run(["lean","--version"],env):
            raise SystemExit("Use Lean 4.33.1 for this replay.")
        lean = ["lean","-j2","-DwarningAsError=true"]
        for group in GROUPS:
            for name in group:
                run([*lean,"-R",".","-o",str(Path(tmp)/(name+".olean")),name+".lean"],env)
            output=run(["leanchecker","--verbose",*group],env)
            if sorted(re.findall(r"^replaying (\S+)$",output,re.M)) != sorted(group):
                raise SystemExit("Incorrect kernel coverage")
            if args.second:
                log=run([str(args.second.resolve()),*group],env)
                if not re.search(r"^checked [1-9][0-9]* declarations$",log,re.M):
                    raise SystemExit("Missing second verifier declaration count")
        out=run([*lean,"Check.lean"],env)
        wanted=re.findall(r"^#print axioms (\S+)",(ROOT/"Check.lean").read_text(encoding="utf-8"),re.M)
        actual=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",out)
        if len(wanted)!=17 or sorted(n for n,_ in actual)!=sorted(wanted):
            raise SystemExit("Missing dependency reports")
        for name,raw in actual:
            if raw and not set(raw.split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
                raise SystemExit("Unexpected dependencies for "+name)
    print("PASS. Eight modules, seven importing examples, 17 dependency reports.")


if __name__=="__main__":
    main()
