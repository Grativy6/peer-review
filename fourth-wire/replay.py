"""Build these local mathematical models in an existing Lean/Mathlib environment."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = ["Majority","Faces","Bounds","Readout","Counter","Decks","Mixes","Control"]
NAMES = [
    "Voter.truth",
    "Voter.product_law",
    "Voter.independent",
    "Voter.equation_nine",
    "Voter.upper",
    "Voter.improves",
    "Voter.one_sixth",
    "Voter.same_shift",
    "Voter.Same.total_eq",
    "Voter.Same.classify",
    "Voter.effect",
    "Voter.Same.error",
    "Voter.Same.repair",
    "Voter.Same.identify",
    "Voter.panel_same",
    "Voter.all_four",
    "Voter.recover",
    "Voter.panel_risk",
    "Voter.endpoints",
    "Voter.min_odd",
    "Voter.feasible",
    "Voter.worst",
    "Voter.assured_iff",
    "Voter.two_cutoffs",
    "Voter.invert",
    "Voter.readout_law",
    "Voter.sign_test",
    "Voter.change_row",
    "Voter.Same.balanced",
    "Voter.change_rate",
    "Voter.counter_contrast",
    "Voter.Same.difference",
    "Voter.Same.one_counter",
    "Voter.Same.visibility",
    "Voter.max_contrast",
    "Voter.unique_counter",
    "Voter.best_gap",
    "Voter.unscaled_gap",
    "Voter.Bench.triple",
    "Voter.Bench.eligible",
    "Voter.Bench.complete",
    "Voter.Bench.model",
    "Voter.Bench.losses",
    "Voter.Bench.three_readings",
    "Voter.Bench.exact_range",
    "Voter.Bench.silent",
    "Voter.Bench.signal",
    "Voter.Bench.quarter",
    "Voter.Bench.agrees",
    "Voter.Bench.reading",
    "Voter.Bench.level",
    "Voter.Bench.target_rate",
    "Voter.Bench.two_rates",
    "Voter.Bench.two_identify",
    "Voter.Bench.one_mix_blind",
    "Voter.Bench.no_single_reader",
    "Voter.Bench.output",
    "Voter.Bench.simple_one",
    "Voter.Bench.simple_two",
    "Voter.Bench.plain_repair",
    "Voter.Bench.both_costs",
    "Voter.Bench.output_contrast",
    "Voter.Bench.combined",
    "Voter.Bench.strongest"
]

def check(ok, message):
    if not ok:
        raise RuntimeError(message)

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--second", type=Path, help="path to a matching Lean4Lean binary")
    args = cli.parse_args()
    paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
    with TemporaryDirectory(prefix="fourth-wire-") as temp:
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
