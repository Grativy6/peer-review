"""Run with Python 3.10+ in a prepared Lean 4.34.1 / Mathlib v4.34.1 environment."""
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
lean = shutil.which("lean")
if not lean:
    raise SystemExit("Please provide Lean on PATH.")
ver = subprocess.check_output([lean, "--version"], text=True).strip()
if "version 4.34.1," not in ver:
    raise SystemExit(f"Expected Lean 4.34.1. Found {ver}")
print(ver, flush=True)
paths = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
if not any((p / "Mathlib.olean").is_file() for p in paths):
    raise SystemExit("Use lake env in a prepared Mathlib project. See VERIFY.md.")
with TemporaryDirectory(prefix="bell-cards-") as tmp:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + list(map(str,paths))))
    for mod in ("Page199", "Bell", "Rigidity", "Deck", "Reveal", "Counts", "Check"):
        cmd = [lean, "-j3", "-DautoImplicit=false", "-DwarningAsError=true",
               "-o", str(Path(tmp) / (mod + ".olean")), mod + ".lean"]
        print("Building", mod, flush=True)
        p = subprocess.run(cmd, cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        print(p.stdout, end="", flush=True)
        if p.returncode:
            raise SystemExit(p.returncode)
    expected = re.findall(r'^#print axioms (\S+)', (root/"Check.lean").read_text(encoding="utf8"), re.M)
    checked = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", p.stdout)
    if [name for name, _ in checked] != expected or len(expected)!=21 or len(set(expected))!=21:
        raise SystemExit("Unexpected axiom report")
    for name, axioms in checked:
        if set(axioms.split(", ")) != {"propext","Quot.sound","Classical.choice"}:
            raise SystemExit("Unexpected axioms for "+name)
print("All 21 axiom reports passed.")
