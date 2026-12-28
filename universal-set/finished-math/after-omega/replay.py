"""After Omega. Rebuild the two parent studies and the new modules offline.
No network fetch. Use the pinned Lean and Mathlib environment in VERIFY.md.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "receipt-for-the-receipt"
PINS = {
    "FinishedMath": "8fb6a888b311c2c83048e2fd749e1b7ae5e4b848001f6a8b37368a480f1ef401",
    "Rounds": "af582d7c4cb99cdbbace64b7ffda0e7db2b48c76b505bd06f2e3e7f6dfda5350",
    "Histories": "28c6e4b69098a6488e79a6fbd63334f216ab3b6b42003d4ba99563b32c42560c",
    "Archive": "04dc94e6916c2caf57a144d0f3ac3067247d8d90249d830aea3583b577bf754e",
    "Forever": "fe1828ec71e4dd56b8851f4bdae8b602e439406e985d9e8daa3fd17aec342d24",
    "Ledger": "3a309ac603bb8fe57e7395785115ae0bc4aa951bb4420dc5b9e392613bbf3f97",
    "Pending": "fee5bfcabde7d9ca8a2e90835a0469f2190e8b2f466563c817a39ce229a7b1ed",
}
STUDY = ["FirstLimit", "Deadline", "Clock", "Drawer", "Handoff", "Price", "Admission"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run():
    version = subprocess.check_output(["lean", "--version"], cwd=HERE, text=True)
    print(version.strip())
    require("version 4.34.1," in version, "Please use Lean 4.34.1")
    paths = [str(Path(p).resolve()) for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
    with TemporaryDirectory(prefix="after-omega-") as out:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([out]+paths))
        original, current = 0, 0
        for name in [*PINS, *STUDY]:
            folder = HERE if name in STUDY else PREVIOUS
            if name == "FinishedMath":
                folder = HERE.parent
            src = folder / (name+".lean")
            raw = src.read_bytes()
            if name in PINS:
                require(hashlib.sha256(raw).hexdigest() == PINS[name], "Check parent version " + name)
            want = re.findall(r"^#print axioms ([\w.]+)$", raw.decode(), re.M)
            if name == "FinishedMath":
                want = ["FinishedMath." + n for n in want]
            target = Path(out)/(name+".olean")
            p = subprocess.run(["lean", "-j2", "--trust=0", "-DwarningAsError=true",
                                "-o", str(target), src.name], cwd=folder, env=env,
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
            print(p.stdout, end="", flush=True)
            require(p.returncode == 0 and target.is_file(), "Failed " + name)
            reports = re.findall(r"'([\w.]+)' (?:does not depend on any axioms|"
                                 r"depends on axioms:\s*\[([^\]]*)\])", p.stdout)
            require([n for n, deps in reports] == want and len(want)>0, "Unexpected reports in "+name)
            for n, deps in reports:
                require(not deps or set(deps.split(", ")) <= ALLOWED, "Inspect "+n)
            if name in PINS:
                original += len(reports)
            else:
                current += len(reports)
        require((original,current) == (46,50), "Expected 46 earlier and 50 new reports")
        print(f"PASS. {original} earlier and {current} new axiom reports checked.")


if __name__ == "__main__":
    run()
