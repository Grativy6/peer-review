"""Offline Lean replay, starting with the published definition of file."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "FinishedMath.lean"
DIGEST = "8fb6a888b311c2c83048e2fd749e1b7ae5e4b848001f6a8b37368a480f1ef401"
GOALS = {
    "Rounds": "labels_survive total_pages filed missed next_repair second_receipt",
    "Histories": "coordinates prefix_iff fixed_forever appended_iff",
    "Archive": "eventually_follows extend_page every_page countable_archive unfileable",
    "Forever": "avoid_row free_bits beyond_any_list department",
    "Ledger": "pages_positive halves vanishes inside two_sizes",
    "Pending": "fixed_size collision pending_only cutoff_certificate negative_certificate",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def need(ok, msg):
    if not ok:
        raise SystemExit(msg)


def replay():
    need(BASE.exists() and sha256(BASE.read_bytes()).hexdigest() == DIGEST,
         "Expected the pinned FinishedMath.lean in the parent folder")
    version = subprocess.check_output(["lean", "--version"], cwd=HERE, text=True)
    print(version.strip(), flush=True)
    need("version 4.34.1," in version, "Select Lean 4.34.1 with its Mathlib release")
    with TemporaryDirectory(prefix="department-") as out:
        paths = [out]+[str(Path(p).resolve()) for p in
                       os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
        count = 0
        for name in ["FinishedMath", *GOALS]:
            src = BASE if name == "FinishedMath" else HERE/(name+".lean")
            target = Path(out)/(name+".olean")
            result = subprocess.run(["lean", "-j2", "--trust=0", "-DwarningAsError=true",
                                     "-o", str(target), src.name],
                                    env=env, cwd=src.parent, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, timeout=300)
            print(result.stdout, end="", flush=True)
            need(result.returncode == 0 and target.exists(), "Compilation failed in " + name)
            matches = re.findall(r"'(\w+\.\w+)' (?:does not depend on any axioms|"
                                 r"depends on axioms:\s*\[([^\]]*)\])", result.stdout)
            for full, deps in matches:
                need(not deps or set(deps.split(", ")) <= ALLOWED, "Unexpected axiom in " + full)
            if name == "FinishedMath":
                need(len(matches) == 17, "Expected the original 17 reports")
            else:
                expected = ["Receipt."+goal for goal in GOALS[name].split()]
                need([full for full, _ in matches] == expected, "Unexpected reports in " + name)
                count += len(matches)
        print(f"OK. Original 17 reports and {count} follow-up reports checked.")


if __name__ == "__main__":
    replay()
