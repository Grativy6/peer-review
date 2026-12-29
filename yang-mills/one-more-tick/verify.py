"""Offline replay for the probe clients. Use a pinned Lake environment for --lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def inventory():
    seen = set()
    for line in (ROOT/"SHA256SUMS").read_text(encoding="utf8").splitlines():
        h, f = line.split("  ", 1)
        require(Path(f).name == f and f not in seen and sha(ROOT/f)==h, "Changed file "+f)
        seen.add(f)
    record = json.loads((ROOT/"inventory.json").read_bytes())
    require({k+".lean" for k in record["clients"]}=={f for f in seen if f.endswith(".lean")},
            "Module list differs")
    require({"README.md","MAP.md","inventory.json","verify.py","checks.py","lean-toolchain","explore.html"} <= seen,
            "Incomplete packet")
    print(len(seen),"packet files checked.",flush=True)
    subprocess.run([sys.executable,"-B",str(ROOT/"checks.py")],check=True)
    return record

def formal(record, project, rebuild, clients_only):
    project = project.resolve() if project else None
    if not clients_only:
        require(project is not None, "Use --project for the Wilson clients.")
        manifest = project/"lake-manifest.json"
        require(sha(manifest)==record["manifest"], "Wrong dependency manifest")
        require(next(r["rev"]for r in json.loads(manifest.read_bytes())["packages"]if r["name"]=="mathlib")==PIN,
                "Wrong Mathlib pin")
        for mod,h in record["prerequisites"].items():
            require(re.fullmatch(r"\w+(\.\w+)*",mod), "Unexpected module name")
            f=Path(mod.replace(".","/")+".lean")
            require(sha(project/f)==h, "Source mismatch: "+mod)
            if not rebuild:
                require((project/".lake/build/lib/lean"/f.with_suffix(".olean")).is_file(),
                        "Unbuilt prerequisite: "+mod+". Use --rebuild.")
        print(len(record["prerequisites"]),"upstream source digests checked.",flush=True)
    with tempfile.TemporaryDirectory() as work:
        work=Path(work)
        paths=[str(work)]
        if project and not clients_only and not rebuild:
            paths.append(str(project/".lake/build/lib/lean"))
        for p in os.environ.get("LEAN_PATH","").split(os.pathsep):
            if p:paths.append(str(Path(p).resolve()))
        env={**os.environ,"LEAN_PATH":os.pathsep.join(paths),"LEAN_NUM_THREADS":"2"}
        def run(*args):
            p=subprocess.run(args,env=env,cwd=Path.cwd(),capture_output=True,timeout=1800)
            log=(p.stdout+p.stderr).decode("utf8","replace")
            require(p.returncode==0,log[-2000:])
            return log
        require(run("lean","--githash").strip()==LEAN, "Use the pinned Lean 4.36.0 compiler.")
        def build(base,mod):
            f=Path(mod.replace(".","/")+".lean")
            dest=work/f.with_suffix(".olean")
            dest.parent.mkdir(exist_ok=True,parents=True)
            out=run("lean","-R",str(base),"-j2","-o",str(dest),str(base/f))
            log=run("leanchecker","--verbose",mod)
            require("replaying "+mod in log, "Missing kernel replay: "+mod)
            return out
        if rebuild and not clients_only:
            for i,m in enumerate(record["prerequisites"],1):
                build(project,m)
                if i%25==0:print(i,"prerequisites passed",flush=True)
        seen=set()
        for name,witness in record["clients"].items():
            if clients_only and witness["upstream"]:continue
            src=(ROOT/(name+".lean")).read_text(encoding="utf8")
            require(not re.search(r"\b(sorry|admit|unsafe|native_decide|axiom)\b",src),"Unexpected proof shortcut")
            out=build(ROOT,name)
            info=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",out)
            require([k for k,d in info]==witness["declarations"],"Audit list changed in "+name)
            require("warning:" not in out and "sorryAx" not in out,out[:1200])
            for n,deps in info:
                require(n not in seen and set(deps.split(", "))<={"","Classical.choice","propext","Quot.sound"},n)
                seen.add(n)
            print(name,len(info),"reports and kernel replay passed.",flush=True)
        print(len(seen),"distinct probe reports passed.",flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",action="store_true",help="Elaborate and replay the client modules")
    p.add_argument("--project",type=Path,help="YM_Gap_CP120_B20_v001 release directory")
    p.add_argument("--rebuild",action="store_true",help="Rebuild the clients' upstream closure in a temporary directory")
    p.add_argument("--only-mathlib",action="store_true",help="Check only the clients with no imports from the paper")
    a=p.parse_args()
    record=inventory()
    if a.lean or a.rebuild or a.only_mathlib:
        formal(record,a.project,a.rebuild,a.only_mathlib)

