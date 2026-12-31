"""Check the packet offline or replay the Steady proofs with both kernels."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
PINS = {
    "Steady.lean": "a39643166f5c30fcae6c9800ee7cd5dd940dca18acbf7be1ec43451578221c66",
    "Steady.v": "8019039393f0da426eb828266b391dd21b2a8d6ce20c62f34448fc5309c1ce74",
}
PAIRS = ["tilt", "carry", "budget", "phases"]
LEAN_NAMES = PAIRS + ["integral_phases"]
LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ROCQ_AXIOMS = ["ClassicalDedekindReals.sig_forall_dec",
               "FunctionalExtensionality.functional_extensionality_dep"]
REPORT = re.compile(r"^'Steady\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", re.M)


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def check_packet():
    seen, sources = set(), {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        entry = re.fullmatch(r"([0-9a-f]{64})  ([^/\\]+)", line)
        require(entry, f"Invalid SHA256SUMS row: {line!r}")
        digest, name = entry.groups()
        path = ROOT / name
        require(name not in seen and path.resolve().parent == ROOT and path.is_file(),
                f"Duplicate, missing or nonlocal file: {name}")
        seen.add(name)
        data = path.read_bytes()
        require(hashlib.sha256(data).hexdigest() == digest, f"Hash mismatch: {name}")
        if name in PINS:
            require(digest == PINS[name], f"Unexpected proof revision: {name}")
            require(not re.search(rb"\b(sorry|sorryAx|axiom|Axiom|Axioms|admit|Admitted|unsafe|native_decide)\b", data),
                    f"Check proof source: {name}")
            sources[name] = data
    require(set(sources) == set(PINS), "Both proof files must appear in SHA256SUMS")
    require({p.name for p in ROOT.iterdir() if p.suffix in {".lean", ".v"}} == set(PINS),
            "Unexpected proof inventory")
    lean = sources["Steady.lean"].decode("utf-8")
    rocq = sources["Steady.v"].decode("utf-8")
    require(re.findall(r"^#print axioms (\w+)$", lean, re.M) == LEAN_NAMES, "Lean target list changed")
    require(re.findall(r"^Print Assumptions (\w+)\.$", rocq, re.M) == PAIRS, "Rocq target list changed")
    print("PASS listed hashes, proof source pins and declaration lists", flush=True)
    return sources


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check-only", action="store_true", help="validate local files without compiling")
    mode.add_argument("--out", type=Path, help="new or empty directory outside this packet for replay products")
    args = ap.parse_args()
    sources = check_packet()
    if args.check_only:
        return
    out = args.out.resolve()
    require(out != ROOT and ROOT not in out.parents, "Choose a directory outside the study")
    out.mkdir(parents=True, exist_ok=True)
    require(not any(out.iterdir()), "Use a fresh empty directory for --out")
    paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_PATH=os.pathsep.join([str(out), *paths]))

    def run(*cmd):
        proc = subprocess.run(cmd, cwd=out, env=env, encoding="utf-8", stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=600)
        require(proc.returncode == 0, proc.stdout[-4000:] or f"Failed: {cmd[0]}")
        return proc.stdout

    require(run("lean", "--githash").strip() == LEAN, "Use Lean 4.36.0")
    version = run("rocq", "--version").strip()
    require("version 9.3.1" in version, "Use Rocq 9.3.1")
    print(run("lean", "--version").strip(), version, sep="\n", flush=True)
    for name, data in sources.items():
        with (out / name).open("xb") as f:
            f.write(data)
        print(name, PINS[name], flush=True)
    lean = run("lean", "-j2", "--trust=0", "-DwarningAsError=true", "-o", "Steady.olean", "Steady.lean")
    print(lean, end="", flush=True)
    rows = REPORT.findall(lean)
    require([name for name, _ in rows] == LEAN_NAMES and "sorryAx" not in lean, "Unexpected Lean reports")
    for name, deps in rows:
        require(not deps or set(deps.split(", ")) <= LEAN_AXIOMS, f"Unexpected assumptions of {name}: {deps}")
    require("replaying Steady" in run("leanchecker", "--verbose", "Steady"), "Missing leanchecker replay")
    reports = run("rocq", "c", "Steady.v")
    print(reports, end="", flush=True)
    blocks = reports.split("Axioms:")[1:]
    require(len(blocks) == len(PAIRS), "Unexpected Rocq report count")
    for name, block in zip(PAIRS, blocks):
        deps = re.findall(r"^([\w.]+)\s*:", block, re.M)
        require(sorted(deps) == sorted(ROCQ_AXIOMS), f"Unexpected assumptions of {name}: {deps}")
    run("rocqchk", "-silent", "Steady")
    print("PASS leanchecker and rocqchk, four corresponding results and one additional Lean result")


if __name__ == "__main__":
    main()
