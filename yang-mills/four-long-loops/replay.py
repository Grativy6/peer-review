"""Check Four Long Loops offline or replay its algebra and Hilbert-space proofs."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
TARGETS = {
    "Corner": ["quadratic", "cubature", "collision", "replacement", "one_leg"],
    "Warm": ["axial", "transverse", "shrink", "sixty_three", "raw", "tangent", "transfer", "warm_bound"],
    "Bridge": ["first", "second", "alternate", "error", "window", "routes"],
    "Readout": ["gram", "visible", "transfer", "strong"],
}
PAIRED = ["Corner", "Warm", "Bridge"]
PINS = {
    "Corner.lean": "36d2c7b99dfb9fcf038bb47ca659bfbb17610a81f5f7b34b42b08d7dbbbe78db",
    "Corner.v": "64721c1cafbe320af47983a746ae16e9fb59dc1e26aab2bc7cacc9e69aa7ade0",
    "Warm.lean": "814aa4955cd5b2ce275e65a2ede34b2f38c3ea288fe889dfa558fe701d34bbf8",
    "Warm.v": "913675c0ce8fbdbf743d7ef1abe178ba066029b1f6eb75a022484b0393fd94e7",
    "Bridge.lean": "d74265ce465d48332f39d5556b22533d6b0341eb534c5bd181afd890369acf24",
    "Bridge.v": "5b6e2fa487e93b66f5ee1cb1ea0f524b144eea857ee0e218274ff9df8c88da3e",
    "Readout.lean": "2b272d31e81cb61ae22015a9b22eb66a48ed6d96491c64ec1a3e43c1e20d4c36",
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
    require(set(sources) == set(PINS), "All seven proof sources must appear in SHA256SUMS")
    require({p.name for p in ROOT.iterdir() if p.suffix in {".lean", ".v"}} == set(PINS),
            "Unexpected proof inventory")
    for module, names in TARGETS.items():
        lean = sources[module + ".lean"].decode("utf-8")
        require(re.findall(r"^#print axioms (\w+)$", lean, re.M) == names, f"Lean targets: {module}")
        if module in PAIRED:
            rocq = sources[module + ".v"].decode("utf-8")
            require(re.findall(r"^Print Assumptions (\w+)\.", rocq, re.M) == names, f"Rocq targets: {module}")
    print("PASS listed hashes, seven proof source pins and declaration lists", flush=True)
    return sources


def check_lean(module, log):
    rows = LEAN_REPORT.findall(log)
    names = [module + "." + name for name in TARGETS[module]]
    require("sorryAx" not in log and [name for name, _ in rows] == names, f"Check Lean reports in {module}")
    for name, deps in rows:
        expected = ["propext"] if name == "Bridge.routes" else LEAN_AXIOMS
        require(sorted(deps.split(", ")) == sorted(expected), f"Unexpected assumptions of {name}: {deps}")


def check_rocq(module, log):
    blocks = ROCQ_REPORT.split(log)[1:]
    require(len(blocks) == 2 * len(TARGETS[module]), f"Check Rocq report count in {module}")
    for name, kind, body in zip(TARGETS[module], blocks[::2], blocks[1::2]):
        deps = re.findall(r"^([\w.]+)\s*:", body, re.M)
        if module == "Bridge" and name == "routes":
            require(kind == "Closed under the global context" and not deps, "Check Bridge.routes")
        else:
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
    print("PASS leanchecker and rocqchk, 23 Lean reports including 19 corresponding Rocq reports")


if __name__ == "__main__":
    main()
