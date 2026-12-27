"""Build these local mathematical models in an existing Lean/Mathlib environment."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = ["Channel", "Codes", "Questions", "Frontier"]
NAMES = [
    "Pentagon.two_rows",
    "Pentagon.at_most_five",
    "Pentagon.each_used",
    "Pentagon.covers",
    "Pentagon.shannon_works",
    "Pentagon.single_use",
    "Pentagon.all_codes",
    "Pentagon.patterns_work",
    "Pentagon.unique_parameter",
    "Pentagon.ten_parameters",
    "Pentagon.normalize_read",
    "Pentagon.restore_read",
    "Pentagon.to_shannon",
    "Pentagon.from_shannon",
    "Pentagon.transcript_injective",
    "Pentagon.early_injective",
    "Pentagon.answer_two",
    "Pentagon.necessary",
    "Pentagon.every_code_lower",
    "Pentagon.keep_works",
    "Pentagon.ask2_works",
    "Pentagon.ask3_works",
    "Pentagon.tradeoff",
    "Pentagon.exact_budget",
    "Pentagon.four_fit",
    "Pentagon.four_ceiling"
]

def check(ok, message):
    if not ok:
        raise RuntimeError(message)

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--second", type=Path, help="path to a matching Lean4Lean binary")
    args = cli.parse_args()
    paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
    with TemporaryDirectory(prefix="five-messages-") as temp:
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
                check(len(re.findall(r"^example ",b.decode(),re.M))==10, "client count")
        check(sorted(k for k,_ in reports)==sorted(NAMES),"missing or extra reports")
        for name,deps in reports:
            check(not deps or set(deps.split(", ")) <= {"propext","Classical.choice","Quot.sound"},name)
        log=run("leanchecker","--verbose",*MODULES)
        check(sorted(re.findall(r"^replaying (\S+)$",log,re.M))==sorted(MODULES),"kernel coverage")
        if args.second:
            log=run(str(args.second.resolve()),*MODULES)
            check(re.search(r"^checked [1-9][0-9]* declarations$",log,re.M),"second verifier failed")
    print("PASS. Four modules, ten importing examples and",len(reports),"axiom reports.")

if __name__=="__main__":
    main()
