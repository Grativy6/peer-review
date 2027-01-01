"""Check The First Tick offline or replay its time and normalization proofs."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
TARGETS = {
    "Passage": ["window", "finite_window", "uniform", "moving", "first_tick"],
    "Modes": ["falling", "first", "floor_sum", "tail", "normalized"],
    "Clock": ["integrable", "mode_pos", "decreasing", "one", "fades", "clock", "first_crossing", "physical"],
    "Recover": ["one", "nearby", "return_error"],
}
PAIRED = ["Passage", "Modes"]
PINS = {
    "Passage.lean": "fb2f1a7296c791c75fc512012bff0fd7461843333933253a7f51ef9b8e59d395",
    "Passage.v": "ae23c3fb62ed50311cf23808be5018d595c218c3b0270ddb6afeec8aeedb0ae8",
    "Modes.lean": "aa81c52dd1ef6aa326bfca891b588504814509e59cd4d5dd39cfe342737f1773",
    "Modes.v": "20bfe5cf1e1d28e907ee11781aba4819c38535cce3380c6ac811e564d128d7d7",
    "Clock.lean": "d51c621e924f3a684700c9bb5d69eec0cdaef2234ed5f93e16f7cff62f8fac79",
    "Recover.lean": "27631569dd259de5cbde1354be9709d1de4c987cc705b62c295848187736b783",
}
LEAN_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
ROCQ_AXIOMS = ["ClassicalDedekindReals.sig_forall_dec",
               "FunctionalExtensionality.functional_extensionality_dep"]
LEAN_REPORT = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", re.M)
ROCQ_REPORT = re.compile(r"^(Axioms:|Closed under the global context)$", re.M)


def require(ok, why):
    if not ok:
        raise SystemExit(why)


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
    require(set(sources) == set(PINS), "All six proof sources must appear in SHA256SUMS")
    require({p.name for p in ROOT.iterdir() if p.suffix in {".lean", ".v"}} == set(PINS),
            "Unexpected proof inventory")
    for module, names in TARGETS.items():
        lean = sources[module + ".lean"].decode("utf-8")
        require(re.findall(r"^#print axioms (\w+)$", lean, re.M) == names, f"Lean targets: {module}")
        if module in PAIRED:
            rocq = sources[module + ".v"].decode("utf-8")
            require(re.findall(r"^Print Assumptions (\w+)\.", rocq, re.M) == names, f"Rocq targets: {module}")
    print("PASS listed hashes, six proof source pins and declaration lists", flush=True)
    return sources


def check_lean(module, log):
    rows = LEAN_REPORT.findall(log)
    namespace = "Tick" if module == "Clock" else module
    names = [namespace + "." + name for name in TARGETS[module]]
    require("sorryAx" not in log and [name for name, _ in rows] == names, f"Check Lean reports in {module}")
    for name, deps in rows:
        require(sorted(deps.split(", ")) == sorted(LEAN_AXIOMS), f"Unexpected assumptions of {name}: {deps}")


def check_rocq(module, log):
    blocks = ROCQ_REPORT.split(log)[1:]
    require(len(blocks) == 2 * len(TARGETS[module]), f"Check Rocq report count in {module}")
    for name, kind, body in zip(TARGETS[module], blocks[::2], blocks[1::2]):
        deps = re.findall(r"^([\w.]+)\s*:", body, re.M)
        require(kind == "Axioms:" and sorted(deps) == sorted(ROCQ_AXIOMS),
                f"Unexpected assumptions of {module}.{name}: {deps}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check-only", action="store_true", help="check packet files without compiling")
    mode.add_argument("--out", type=Path, help="new or empty replay directory outside the study")
    args = ap.parse_args()
    sources = check_packet()
    if args.check_only:
        return
    out = args.out.resolve()
    require(out != ROOT and ROOT not in out.parents, "Choose a directory outside this packet")
    out.mkdir(parents=True, exist_ok=True)
    require(not any(out.iterdir()), "Use a new or empty directory for --out")
    paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_PATH=os.pathsep.join([str(out), *paths]))

    def run(*cmd):
        proc = subprocess.run(cmd, cwd=out, env=env, encoding="utf-8", stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=600)
        require(proc.returncode == 0, f"Failed: {' '.join(cmd)}\n{proc.stdout[-4000:]}")
        return proc.stdout

    require(run("lean", "--githash").strip() == LEAN, "Use Lean 4.36.0")
    version = run("rocq", "--version").strip()
    require("version 9.3.1" in version, "Use Rocq 9.3.1")
    print(run("lean", "--version").strip(), version, sep="\n", flush=True)
    for name, digest in PINS.items():
        with (out / name).open("xb") as f:
            f.write(sources[name])
        print(name, digest)
    for module, names in TARGETS.items():
        lean = run("lean", "-j2", "--trust=0", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean")
        print(lean, end="", flush=True)
        check_lean(module, lean)
        require("replaying " + module in run("leanchecker", "--verbose", module),
                f"Missing leanchecker replay: {module}")
        if module in PAIRED:
            rocq = run("rocq", "c", module + ".v")
            print(rocq, end="", flush=True)
            check_rocq(module, rocq)
        print("PASS", module, len(names), "reports", flush=True)
    run("rocqchk", "-silent", *PAIRED)
    print("PASS leanchecker and rocqchk, 21 Lean reports including 10 corresponding Rocq reports")


if __name__ == "__main__":
    main()
