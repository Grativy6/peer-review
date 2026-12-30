"""Replay a local parody with installed dependencies. No network or installs."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
THEOREMS = """prefix_exact positive all_green continuum_limits_are_resolved
corner_zero numbers_zero appeal identical no_reader half_ticket""".split()
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def run(*cmd, source=None, reject=False):
    result = subprocess.run(cmd, env=env, cwd=tmp, input=source, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
    require((result.returncode != 0) == reject, f"Unexpected status for {cmd}\n{result.stdout}")
    return result.stdout


with tempfile.TemporaryDirectory(prefix="green-light-") as tmp:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + [
        str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]))
    for file in ["GreenLight.lean", "GreenLight.v"]:
        data = (HERE / file).read_bytes()
        print(hashlib.sha256(data).hexdigest(), file)
        shutil.copyfile(HERE / file, Path(tmp) / file)
    print(run("lean", "--version").strip())
    require(run("lean", "--githash").strip() == "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", "Use Lean 4.36.0")
    lean = ["lean", "-j2", "--trust=0", "-DwarningAsError=true"]
    out = run(*lean, "-o", "GreenLight.olean", "GreenLight.lean")
    print(out, end="")
    reports = re.findall(r"'GreenLight\.(\w+)' depends on axioms: \[([^\]]*)\]", out)
    require([n for n, _ in reports] == THEOREMS and
            all(set(a.split(", ")) <= STANDARD for _, a in reports), "Check the reports")
    kernel = run("leanchecker", "--verbose", "GreenLight")
    require("replaying GreenLight" in kernel, kernel[-800:])
    print("PASS leanchecker replay")
    # Identical term, same imported declarations. Only the requested type changes.
    client = """import GreenLight
open GreenLight Filter Topology
example : TARGET :=
  continuum_limits_are_resolved False 17
"""
    run(*lean, "--stdin", source=client.replace("TARGET", "Tendsto (fun n => lamp (reading False 17 n)) atTop (𝓝 1)"))
    error = run(*lean, "--stdin", source=client.replace("TARGET", "FloorOften (reading False 17)"), reject=True)
    require("type mismatch" in error.lower() and "FloorOften" in error and "Tendsto" in error, error)
    print("PASS same proof term rejected for the stronger request")
    print(error.strip())
    print(run("rocq", "--version").strip())
    rocq = run("rocq", "c", "GreenLight.v")
    require(rocq.count("Closed under the global context") == 3, rocq)
    print(rocq, end="")
    run("rocqchk", "-silent", "GreenLight")
    print("PASS rocqchk replay")
