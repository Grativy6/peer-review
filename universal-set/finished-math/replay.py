"""Recheck the department's press release with Lean 4.34.1 and Mathlib."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CLEAN = {"consciousness_is_resolved", "two_equals_three", "accounts_department",
         "resolved_iff", "preserved", "same_old_missing", "no_final_catalogue"}
EXPECTED = CLEAN | {"no_fine_print", "both_stamped", "resolved_does_not_mean_yes",
                    "all_green", "decoder_iff_empty", "keep_answers", "on_file",
                    "missing", "how_many", "seventeen"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def need(test, explanation):
    if not test:
        raise SystemExit(explanation)


def run():
    release = subprocess.check_output(["lean", "--version"], text=True, cwd=ROOT)
    print(release.strip())
    need("version 4.34.1," in release, "Use Lean 4.34.1")
    with tempfile.TemporaryDirectory(prefix="finished-math-") as tmp:
        paths = [tmp]+[str(Path(p).resolve()) for p in
                       os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
        lean = ["lean", "-j2", "--trust=0", "-DwarningAsError=true"]

        def invoke(args, source=None):
            return subprocess.run(lean+args, text=True, input=source, cwd=ROOT, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)

        target = Path(tmp)/"FinishedMath.olean"
        positive = invoke(["-o", str(target), "FinishedMath.lean"])
        print(positive.stdout, end="")
        need(positive.returncode == 0 and target.is_file(), "Main compilation failed")
        out = positive.stdout
        found = set(re.findall(r"'FinishedMath\.(\w+)' does not depend on any axioms", out))
        need(found == CLEAN, "Unexpected axiom-free declarations")
        for name, items in re.findall(r"'FinishedMath\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", out):
            need(name not in found and set(items.split(", ")) <= ALLOWED, "Check " + name)
            found.add(name)
        need(found == EXPECTED, "Missing or unexpected reports")
        need("(as_previously_established : ConsciousnessIsResolved) : ConsciousnessIsResolved"
             in " ".join(out.split()), "The hypothesis moved")
        print("All 17 requested axiom reports checked.")
        # The negative control tries to use the implication without its premise.
        common = "import FinishedMath\nopen FinishedMath\n"
        good = invoke(["--stdin"], common +
                      "example : (2 : ℕ) = 3 → (2 : ℕ) = 3 := two_equals_three\n")
        need(good.returncode == 0, "The positive control did not import\n" + good.stdout)
        bad = invoke(["--stdin"], common +
                     "example : (2 : ℕ) = 3 := consciousness_is_resolved ((2 : ℕ) = 3)\n")
        print("Deliberate negative control")
        print(bad.stdout, end="")
        need(bad.returncode != 0 and bad.stdout.count("error:") == 1 and
             "Type mismatch" in bad.stdout and "2 = 3 → 2 = 3" in bad.stdout and
             "but is expected to have type 2 = 3" in " ".join(bad.stdout.split()),
             "Expected exactly the missing-premise error")
        print("PASS. The implication checked. Its promotion to 2 = 3 was rejected.")


if __name__ == "__main__":
    run()
