"""Review 17. Replay the local lemmas in a prepared Lean/Mathlib environment."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, check_output, PIPE, STDOUT
import os
import re

HERE = Path(__file__).resolve().parent
EXPECTED = {
    "Recovery": "pointwise_image proper_image member_low recover",
    "Differences": "escape first_exists spread_unbounded ground_choice",
    "Obstruction": "dense_omission frozen_omission outsider two_posets",
    "Names": "mem_val high_conditions cutoff_obstruction rank_value",
    "Control": "control",
    "ShortNames": "recode short_name_iff one_sided",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def need(ok, message):
    if not ok:
        raise SystemExit(message)


def main():
    version = check_output(["lean", "--version"], cwd=HERE, text=True)
    print(version.strip(), flush=True)
    need("version 4.34.1," in version, "Use Lean 4.34.1 and the pinned Mathlib")
    paths = [str(Path(x).resolve()) for x in os.getenv("LEAN_PATH", "").split(os.pathsep) if x]
    with TemporaryDirectory(prefix="tower-review-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp]+paths))
        total = 0
        for module, names in EXPECTED.items():
            source = HERE / (module+".lean")
            out = Path(tmp)/(module+".olean")
            proc = run(["lean", "-j2", "--trust=0", "-DwarningAsError=true", "-o",
                        str(out), source.name], cwd=HERE, env=env, text=True,
                       stdout=PIPE, stderr=STDOUT, timeout=300)
            print(proc.stdout, end="", flush=True)
            need(proc.returncode == 0 and out.is_file(), "Compile failure in "+module)
            reports = re.findall(r"'(TowerReview\.\w+)' (?:does not depend on any axioms|"
                                 r"depends on axioms:\s*\[([^\]]*)\])", proc.stdout)
            need([name for name,_ in reports] == ["TowerReview."+n for n in names.split()],
                 "Check the report list in "+module)
            for name, deps in reports:
                need(not deps or set(deps.split(", ")) <= ALLOWED, "Check "+name)
                total += 1
        need(total == 20, "Unexpected number of reports")
        print("PASS. Six local modules and 20 axiom reports. Hypotheses remain explicit.")
        print("No kernel verification of the manuscript or of Tower Sealing is asserted.")


if __name__ == "__main__":
    main()
