"""Check The Whole Ring packet offline, or replay its group and energy proofs."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
# Import order matters. The namespace is not always the file name.
TARGETS = {
    "Banks": ("Banks", ["decode", "reverse_edge", "join", "telescope", "closed",
                        "read_loop", "left_action", "left_trace"]),
    "Price": ("Perimeter", ["variance", "marked", "lift", "costs", "mass", "leak",
                            "tangent", "concave"]),
    "Moment": ("RingTime", ["intStep", "intEnergy", "mean", "lower", "upper"]),
    "Inverse": ("RingTime", ["cap_int", "clipped", "inverse_moment"]),
    "BothEnds": ("RingTime", ["sandwich", "crossing", "later"]),
}
PAIRED = ["Banks", "Price"]
PINS = {
    "Banks.lean": "63be8a8ba843fa62ad83d06e0e6268fa56d085498237ed3e570ede7cf3f38cf0",
    "Banks.v": "080e85119d7c8902f08c18b9f22dc3545df900b077e8bf5f530a66768f91da21",
    "Price.lean": "41d54134bf69ce3c1cbdef1377b23732a053feeeb5379c31ab68093cf52bd74b",
    "Price.v": "8191d9f014e5f7aabd869bd17c0bf599a94cbee4d9445558992db01c6ac801fd",
    "Moment.lean": "6bd019fd68348ebb2e4664f0f98d2d24d6dc457ebd345ec9f84ee5587e532b9e",
    "Inverse.lean": "4714211b09638c4f41a534b24c939df32c8f356c8c6103a066285a08b0b53cde",
    "BothEnds.lean": "51e87403455cb62d6720453790ad71c71cc24c9a5acc9033530c80ee6a74d134",
}
GROUP = {"decode", "reverse_edge", "join", "telescope", "closed", "read_loop"}
LEAN_REAL = ["propext", "Classical.choice", "Quot.sound"]
ROCQ_REAL = ["ClassicalDedekindReals.sig_forall_dec",
             "FunctionalExtensionality.functional_extensionality_dep"]
ROCQ_EXP = ROCQ_REAL + ["ClassicalDedekindReals.sig_not_dec", "Classical_Prop.classic"]
LEAN_REPORT = re.compile(r"^'([^'\n]+)' depends on axioms: \[([^\]\n]*)\]$", re.M)
ROCQ_REPORT = re.compile(r"^(Axioms:|Closed under the global context)$", re.M)


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def check_packet():
    seen, sources = set(), {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        entry = re.fullmatch(r"([0-9a-f]{64})  ([^/\\:]+)", line)
        require(entry, f"Invalid SHA256SUMS row: {line!r}")
        digest, name = entry.groups()
        path = ROOT / name
        require(name not in seen and not path.is_symlink() and path.resolve().parent == ROOT
                and path.is_file(), f"Duplicate, missing or nonlocal file: {name}")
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
    for module, (_, names) in TARGETS.items():
        lean = sources[module + ".lean"].decode("utf-8")
        require(re.findall(r"^theorem (\w+)\b", lean, re.M) == names
                and re.findall(r"^#print axioms (\w+)$", lean, re.M) == names, f"Lean targets: {module}")
        if module in PAIRED:
            rocq = sources[module + ".v"].decode("utf-8")
            require(re.findall(r"^Theorem (\w+)\b", rocq, re.M) == names
                    and re.findall(r"^Print Assumptions (\w+)\.$", rocq, re.M) == names,
                    f"Rocq targets: {module}")
    print("PASS listed hashes, seven proof source pins and declaration lists", flush=True)
    return sources


def check_lean(module, log):
    namespace, names = TARGETS[module]
    rows = LEAN_REPORT.findall(log)
    require("sorryAx" not in log and "does not depend on any axioms" not in log
            and [full for full, _ in rows] == [namespace + "." + n for n in names],
            f"Check Lean reports in {module}")
    for name, (full, deps) in zip(names, rows):
        expected = ["propext"] if module == "Banks" and name in GROUP else LEAN_REAL
        require(sorted(deps.split(", ")) == sorted(expected), f"Unexpected assumptions of {full}: {deps}")


def check_rocq(module, log):
    # Rocq prints anonymous blocks in the order of the pinned Print commands.
    names = TARGETS[module][1]
    blocks = ROCQ_REPORT.split(log)[1:]
    require(len(blocks) == 2 * len(names), f"Check Rocq report count in {module}")
    for name, kind, body in zip(names, blocks[::2], blocks[1::2]):
        if module == "Banks" and name in GROUP:
            require(kind == "Closed under the global context" and not body.strip(),
                    f"Expected a closed proof of {module}.{name}")
            continue
        expected = ROCQ_EXP if module == "Price" and name in {"tangent", "concave"} else ROCQ_REAL
        deps = re.findall(r"^([^\s:]+)[ \t]*:", body, re.M)
        require(kind == "Axioms:" and sorted(deps) == sorted(expected),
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
    require(os.pathsep not in str(out), "Choose a path without the LEAN_PATH separator")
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
    require(re.search(r"\bversion 9\.3\.1(?:\s|$)", version), "Use Rocq 9.3.1")
    print(run("lean", "--version").strip(), version, sep="\n", flush=True)
    for name, digest in PINS.items():
        with (out / name).open("xb") as f:
            f.write(sources[name])
        print(name, digest)
    for module, (_, names) in TARGETS.items():
        lean = run("lean", "-j2", "--trust=0", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean")
        print(lean, end="", flush=True)
        check_lean(module, lean)
        require(re.search(r"\breplaying " + re.escape(module) + r"\b", run("leanchecker", "--verbose", module)),
                f"Missing leanchecker replay: {module}")
        if module in PAIRED:
            rocq = run("rocq", "c", module + ".v")
            print(rocq, end="", flush=True)
            check_rocq(module, rocq)
        print("PASS", module, len(names), "reports", flush=True)
    run("rocqchk", "-silent", *PAIRED)
    print("PASS leanchecker and rocqchk, 27 Lean reports including 16 corresponding Rocq reports")


if __name__ == "__main__":
    main()
