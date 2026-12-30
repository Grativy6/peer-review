"""Replay 44 paired statements in Lean and Rocq. See PAIR.md for the human comparison."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
PAIRS = dict(Reports=8, Shift=5, Twin=6, Forever=5, Readers=6, Steps=3,
             Rows=5, Shares=2, Front=4)
REPORT = re.compile(r"^'(?:EchoBox|Separate)\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", re.M)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROCQ_AXIOMS = ["ClassicalDedekindReals.sig_forall_dec",
               "FunctionalExtensionality.functional_extensionality_dep"]


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def main():
    manifest = {}
    for row in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = row.split("  ", 1)
        require(Path(name).name == name and name not in manifest, f"Unexpected entry: {name}")
        manifest[name] = digest
    with tempfile.TemporaryDirectory(prefix="crowd-pair-") as tmp:
        paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
        env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_PATH=os.pathsep.join([tmp, *paths]))

        def run(*cmd):
            p = subprocess.run(cmd, cwd=tmp, env=env, encoding="utf-8",
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
            require(p.returncode == 0, p.stdout[-2500:])
            return p.stdout

        require(run("lean", "--githash").strip() == LEAN, "Use Lean 4.36.0")
        rocq = run("rocq", "--version").strip()
        require("version 9.3.1" in rocq, "Use Rocq 9.3.1")
        print(rocq, run("lean", "--version").strip())
        for a, k in PAIRS.items():
            b = a
            for name in [a + ".lean", b + ".v"]:
                data = (ROOT / name).read_bytes()
                digest = hashlib.sha256(data).hexdigest()
                require(manifest.get(name) == digest, f"Missing or mismatched hash: {name}")
                require(not re.search(rb"\b(sorry|admit|Admitted|Axiom|axiom|unsafe|native_decide)\b",
                                      data), f"Check source: {name}")
                (Path(tmp) / name).write_bytes(data)
                print(name, digest, flush=True)
            out = run("lean", "-j2", "--trust=0", "-DwarningAsError=true", "-o", a + ".olean", a + ".lean")
            names = re.findall(r"^#print axioms (\w+)$", (ROOT / (a + ".lean")).read_text(encoding="utf-8"), re.M)
            rows = REPORT.findall(out)
            require(len(set(names)) == len(names) == k and [n for n, _ in rows] == names,
                    f"Unexpected reports in {a}\n{out}")
            require("sorryAx" not in out, f"Unexpected placeholder in {a}")
            for n, axioms in rows:
                require(not axioms or set(axioms.split(", ")) <= ALLOWED, f"{n}: {axioms}")
            require(f"replaying {a}" in run("leanchecker", "--verbose", a), f"Missing replay: {a}")
            print(out)
            reports = run("rocq", "c", b + ".v")
            print(reports, flush=True)
            targets = re.findall(r"^Print Assumptions (\w+)\.$",
                                 (ROOT / (b + ".v")).read_text(encoding="utf-8"), re.M)
            blocks = reports.split("Axioms:")[1:]
            require(targets == names and len(blocks) == k, f"Check reports in {b}")
            for target, block in zip(targets, blocks):
                found = re.findall(r"^([\w.]+)\s*:", block, re.M)
                require(sorted(found) == sorted(ROCQ_AXIOMS), f"Check assumptions of {target}: {found}")
            print("PASS", a, k, "corresponding reports", flush=True)
        run("rocqchk", "-silent", *PAIRS.keys())
        print("PASS rocqchk and leanchecker for 44 paired targets")


if __name__ == "__main__":
    main()
