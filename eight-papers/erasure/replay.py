"""Build these local mathematical models in an existing Lean/Mathlib environment."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = ["Coimage","Residual","Deficit","Panels","EightEdges","Exceptions","HalfCut"]
NAMES = [
    "Erasure.reachable_iff",
    "Erasure.kernel_test",
    "Erasure.exact_source",
    "Erasure.lost_forever",
    "Erasure.fiber_iff",
    "Erasure.one_fiber",
    "Erasure.residual_zero",
    "Erasure.side_attained",
    "Erasure.increment",
    "Erasure.no_increment",
    "Erasure.side_lower",
    "Erasure.clipped_difference",
    "Erasure.target_bound",
    "Erasure.separated",
    "Erasure.deficit",
    "Erasure.aggregate",
    "Erasure.granularity",
    "Panels.low_rank",
    "Panels.every_subset",
    "Panels.all_blind",
    "Panels.one_more",
    "EightEdges.low_survives",
    "EightEdges.same",
    "EightEdges.lost",
    "EightEdges.distinguish",
    "EightEdges.read_d",
    "EightEdges.fourth_repairs",
    "EightEdges.exact_alphabet",
    "EightEdges.no_bit",
    "EightEdges.first_pair",
    "EightEdges.second_pair",
    "EightEdges.only_two",
    "HalfCut.recenter",
    "HalfCut.median",
    "HalfCut.sharp_scalar",
    "HalfCut.local_transfer",
    "HalfCut.global_transfer"
]
APCI_NAMES = [
    "ErasureClient.exact_linear",
    "ErasureClient.exact_test",
    "ErasureClient.enough",
    "ErasureClient.necessary",
    "ErasureClient.collision_after",
    "ErasureClient.changed_question",
    "ErasureClient.extra_edge",
    "ErasureClient.both_present"
]

def check(ok, message):
    if not ok:
        raise RuntimeError(message)

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--second", type=Path, help="path to a matching Lean4Lean binary")
    cli.add_argument("--apci", type=Path, help="pinned external APCILeanAudit/Interface.lean")
    args = cli.parse_args()
    modules = MODULES.copy()
    required = NAMES.copy()
    paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
    with TemporaryDirectory(prefix="edge-erasure-") as temp:
        wd=Path(temp)
        env=dict(os.environ, LEAN_PATH=os.pathsep.join([temp,*paths]), LEAN_NUM_THREADS="2")
        def run(*argv):
            p=subprocess.run(argv,cwd=wd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            print(p.stdout, end="",flush=True)
            p.check_returncode()
            return p.stdout
        check("819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in run("lean","--version"),"Use Lean 4.33.1")
        reports=[]
        if args.apci:
            raw = args.apci.read_bytes()
            digest = sha256(raw).hexdigest()
            check(digest == "94a81ed49c32457bf40404200f8632edee1bee1784080efbaa0ae02c244f7ab4",
                  "Use the exact pinned APCI interface bytes")
            print("APCILeanAudit/Interface.lean",digest,flush=True)
            (wd/"APCILeanAudit").mkdir()
            (wd/"APCILeanAudit/Interface.lean").write_bytes(raw)
            run("lean","-j2","-DwarningAsError=true","-R",".","-o",
                "APCILeanAudit/Interface.olean","APCILeanAudit/Interface.lean")
            modules.append("APCIClient")
            required.extend(APCI_NAMES)
        else:
            print("External APCI client omitted. Supply --apci for the integration check.")
        for m in [*modules,"Check"]:
            file=m+".lean"
            b=(ROOT/file).read_bytes()
            (wd/file).write_bytes(b)
            print(file,sha256(b).hexdigest(),flush=True)
            out=run("lean","-j2","-DwarningAsError=true","-R",".","-o",m+".olean",file)
            check("warning:" not in out and "error:" not in out, file+" diagnostics")
            reports+=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",out,re.M)
            if m=="Check":
                check(len(re.findall(r"^example ",b.decode(),re.M))==12, "client count")
        check(sorted(k for k,_ in reports)==sorted(required),"missing or extra reports")
        for name,deps in reports:
            check(not deps or set(deps.split(", ")) <= {"propext","Classical.choice","Quot.sound"},name)
        log=run("leanchecker","--verbose",*modules)
        check(sorted(re.findall(r"^replaying (\S+)$",log,re.M))==sorted(modules),"kernel coverage")
        if args.second:
            log=run(str(args.second.resolve()),*modules)
            check(re.search(r"^checked [1-9][0-9]* declarations$",log,re.M),"second verifier failed")
    print("PASS.",len(modules),"modules, twelve importing examples and",len(reports),"axiom reports.")

if __name__=="__main__":
    main()
