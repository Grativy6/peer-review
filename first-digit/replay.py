"""Build these local mathematical models in an existing Lean/Mathlib environment."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = ["Programs","Fork","Split","Tails","Bridge","Finish","Tape","Gap"]
NAMES = [
    "FirstDigit.seen_prim",
    "FirstDigit.first_prim",
    "FirstDigit.description",
    "FirstDigit.ever_iff",
    "FirstDigit.after_hit",
    "FirstDigit.nested",
    "FirstDigit.inside",
    "FirstDigit.dyadic",
    "FirstDigit.first_bit",
    "FirstDigit.no_program_reader",
    "FirstDigit.Fork.equipped",
    "FirstDigit.Fork.mirror_rule",
    "FirstDigit.Fork.valid",
    "FirstDigit.Fork.proper",
    "FirstDigit.Fork.no_flexible_reader",
    "FirstDigit.Fork.no_flexible_compiler",
    "TwoDoors.lower",
    "TwoDoors.attain",
    "TwoDoors.sharp",
    "TwoDoors.two_thirds",
    "TwoDoors.room",
    "TwoDoors.no_room",
    "Tail.move_bound",
    "Tail.prefix_bound",
    "Tail.exact_tail",
    "Tail.expansion",
    "Tail.left_gap",
    "Tail.block_iff",
    "Tail.rational_agrees",
    "Tail.midbound",
    "Tail.safe_header",
    "Tail.samples",
    "Tail.uniform_stream",
    "Tail.range_after",
    "Tail.necessary",
    "Tail.hundred",
    "Tail.unsettled",
    "Tail.finish_iff",
    "Tail.safe_block",
    "Tail.at_100",
    "Tail.arbitrarily_late",
    "Tail.Tape.position",
    "Tail.Tape.arithmetic",
    "Tail.Tape.early_ok",
    "Tail.Tape.blocked",
    "Tail.Tape.planned",
    "Tail.Tape.too_far",
    "Tail.Tape.same_start",
    "Tail.within_two",
    "Tail.four_signs",
    "Tail.third_fails",
    "Tail.exact_gap"
]

def check(ok, message):
    if not ok:
        raise RuntimeError(message)

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--second", type=Path, help="path to a matching Lean4Lean binary")
    args = cli.parse_args()
    paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
    with TemporaryDirectory(prefix="first-digit-") as temp:
        wd=Path(temp)
        env=dict(os.environ, LEAN_PATH=os.pathsep.join([temp,*paths]), LEAN_NUM_THREADS="2")
        def run(*argv):
            p=subprocess.run(argv,cwd=wd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            print(p.stdout, end="",flush=True)
            p.check_returncode()
            return p.stdout
        check("819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in run("lean","--version"),"Use Lean 4.33.1")
        reports=[]
        for m in [*MODULES,"Check"]:
            file=m+".lean"
            b=(ROOT/file).read_bytes()
            (wd/file).write_bytes(b)
            print(file,sha256(b).hexdigest(),flush=True)
            out=run("lean","-j2","-DwarningAsError=true","-R",".","-o",m+".olean",file)
            reports+=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",out,re.M)
            if m=="Check":
                check(len(re.findall(r"^example ",b.decode(),re.M))==14, "client count")
        check(sorted(k for k,_ in reports)==sorted(NAMES),"missing or extra reports")
        for name,deps in reports:
            check(not deps or set(deps.split(", ")) <= {"propext","Classical.choice","Quot.sound"},name)
        log=run("leanchecker","--verbose",*MODULES)
        check(sorted(re.findall(r"^replaying (\S+)$",log,re.M))==sorted(MODULES),"kernel coverage")
        if args.second:
            log=run(str(args.second.resolve()),*MODULES)
            check(re.search(r"^checked [1-9][0-9]* declarations$",log,re.M),"second verifier failed")
    print("PASS. Eight modules, fourteen importing examples and",len(reports),"axiom reports.")

if __name__=="__main__":
    main()
