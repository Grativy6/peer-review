"""Build these local mathematical models in an existing Lean/Mathlib environment."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = ["Ledger", "Motion", "Directions", "Example"]
NAMES = [
    "Ledger.boosted_sum",
    "Ledger.balance",
    "Ledger.subtraction_error",
    "Ledger.rationalize",
    "Ledger.low_speed",
    "Ledger.offset_price",
    "Ledger.calibration_iff",
    "Ledger.mass_change",
    "Ledger.zero_speed_control",
    "Flashes.four_momentum",
    "Flashes.energy_sum",
    "Flashes.same_energy_iff",
    "Flashes.no_recoil_iff",
    "Flashes.recoil_correction",
    "Flashes.angle_determines",
    "Flashes.invisible",
    "Flashes.from_span",
    "Flashes.span_suffices",
    "Flashes.room_for_rays",
    "Flashes.hidden_pair",
    "Flashes.mass_iff_span",
    "Flashes.totals_iff_span",
    "Flashes.observer_bound",
    "Flashes.any_mass",
    "Flashes.Example.agree_in_plane",
    "Flashes.Example.losses",
    "Flashes.Example.no_plane_reader",
    "Flashes.Example.oblique",
    "Flashes.Example.three_suffice",
    "Flashes.Example.fewer_fail",
    "Flashes.Example.all_masses"
]

def check(ok, message):
    if not ok:
        raise RuntimeError(message)

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--second", type=Path, help="path to a matching Lean4Lean binary")
    args = cli.parse_args()
    paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
    with TemporaryDirectory(prefix="two-flashes-") as temp:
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
                check(len(re.findall(r"^example ",b.decode(),re.M))==8, "client count")
        check(sorted(k for k,_ in reports)==sorted(NAMES),"missing or extra reports")
        for name,deps in reports:
            check(not deps or set(deps.split(", ")) <= {"propext","Classical.choice","Quot.sound"},name)
        log=run("leanchecker","--verbose",*MODULES)
        check(sorted(re.findall(r"^replaying (\S+)$",log,re.M))==sorted(MODULES),"kernel coverage")
        if args.second:
            log=run(str(args.second.resolve()),*MODULES)
            check(re.search(r"^checked [1-9][0-9]* declarations$",log,re.M),"second verifier failed")
    print("PASS. Four modules, eight importing examples and",len(reports),"axiom reports.")

if __name__=="__main__":
    main()
