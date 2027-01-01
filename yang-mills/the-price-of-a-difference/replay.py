"""Verify The Price of a Difference or replay it in a compiled Wilson environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
INVENTORY = "ef52d17ef10381ff8590036ef4c81aaea9f09f0b953c8c973cf50b87defbb404"
GROUPS = [
    ("tick", "one-more-tick"), ("whisper", "the-cost-of-a-whisper"),
    ("triangle", "the-other-triangle"), ("six", "six-routes"),
    ("clock", "the-long-clock"), ("signal", "last-signal"),
    ("turns", "both-turns"), ("room", "standing-room"),
]
TARGETS = {
    "Cut": ["split", "bracket", "sharp", "price", "outside"],
    "Stay": ["bend", "stay", "survivor", "choose_real"],
    "Three": ["middle", "pass_back", "pass_forward"],
    "Energy": ["square", "unchanged", "energy_iff"],
    "Twice": ["complex_cut", "integral_cut"],
    "WilsonLead": ["compare", "same_question", "uniform_iff_lead", "lead_iff_gap"],
}
PAIRED = {"Cut", "Stay", "Three"}
PINS = {
    "Cut.lean": "e64f111cc46525c3c7b5bdbde26e55510a979eb4a1ca10bfff715bfb69a7d97e",
    "Cut.v": "db3acdeb7ee9757091ac333e2df6a88d465e1163219516e0d72db35ec3d10181",
    "Stay.lean": "48eb0a8d61b3e1de7607ff72c0c50f283cc1f7af095d62e88bf094ab61383de9",
    "Stay.v": "f1de02f40c15f71064c7e519315ffc2cfce7bd79635ab1ba9c6b3a2060e5064d",
    "Three.lean": "b56f4eadc57a74b85a0c0078e44c700e4b75e01d9f6bee202eef0c7e93565c17",
    "Three.v": "7461fe958985574f73a7489110d51593c0854764a8c61764121b8383ec50a354",
    "Energy.lean": "f2788bd3dd686419ce6cadb8ec2da2ea53db335d929f1fe8e598c87bf6a740da",
    "Twice.lean": "3e014d330499cb6046b79439da8c746ab5871f6a343bea3c9e29ab07f1b56dcf",
    "WilsonLead.lean": "063f54e71efe0cd6ff173ebacd11fc4870e2989d0c74f29f3770f83a9ee87f9c",
}
LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ROCQ_AXIOMS = ["ClassicalDedekindReals.sig_forall_dec",
               "FunctionalExtensionality.functional_extensionality_dep"]
REPORT = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", re.M)


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def checked(path, digest):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, f"Hash mismatch: {path}")
    return data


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
        data = checked(path, digest)
        if name in PINS:
            require(digest == PINS[name], f"Unexpected proof revision: {name}")
            require(not re.search(rb"\b(sorry|sorryAx|axiom|Axiom|Axioms|admit|Admitted|unsafe|native_decide)\b", data),
                    f"Check proof source: {name}")
            sources[name] = data
    require(set(sources) == set(PINS), "All nine proof sources must appear in SHA256SUMS")
    require({p.name for p in ROOT.iterdir() if p.suffix in {".lean", ".v"}} == set(PINS),
            "Unexpected proof inventory")
    for module, names in TARGETS.items():
        lean = sources[module + ".lean"].decode("utf-8")
        require(re.findall(r"^#print axioms (\w+)$", lean, re.M) == names, f"Lean targets: {module}")
        if module in PAIRED:
            rocq = sources[module + ".v"].decode("utf-8")
            require(re.findall(r"^Print Assumptions (\w+)\.$", rocq, re.M) == names, f"Rocq targets: {module}")
    print("PASS packet checksums, nine proof source pins and declaration lists", flush=True)
    return sources


def check_dependencies(project, reviews):
    pins = json.loads(checked(reviews / "all-at-once/inventory.json", INVENTORY))
    lib = project / ".lake/build/lib/lean"
    checked(project / "lake-manifest.json", pins["manifest"])
    for module, digest in pins["release"].items():
        checked(project / (module + ".lean"), digest)
        require((lib / (module + ".olean")).is_file(), f"Build the Wilson release first: {module}")
    parents = {}
    for key, folder in GROUPS:
        for module, record in pins[key].items():
            require(module not in parents and module not in TARGETS, f"Duplicate module: {module}")
            source = reviews / folder / (module + ".lean")
            parents[module] = (checked(source, record["sha256"]), record["names"])
    require(len(parents) == 86, "Wrong predecessor count")
    print(f"PASS {len(pins['release'])} Wilson inputs and 86 earlier client source pins", flush=True)
    return lib, parents


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check-only", action="store_true", help="check packet files without compiling")
    mode.add_argument("--out", type=Path, help="new or empty replay directory outside this study")
    ap.add_argument("--project", type=Path, help="compiled Wilson project root")
    ap.add_argument("--reviews", type=Path, default=ROOT.parent, help="peer-review/yang-mills directory")
    ap.add_argument("--prepared", action="store_true", help="trust 86 compiled clients on LEAN_PATH")
    args = ap.parse_args()
    sources = check_packet()
    if args.check_only:
        return
    if not args.project:
        ap.error("full replay requires --project")
    lib, parents = check_dependencies(args.project.resolve(), args.reviews.resolve())
    out = args.out.resolve()
    require(out != ROOT and ROOT not in out.parents, "Choose a directory outside the packet")
    out.mkdir(parents=True, exist_ok=True)
    require(not any(out.iterdir()), "Use a new or empty directory for --out")
    supplied = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_PATH=os.pathsep.join([str(out), str(lib), *supplied]))

    def run(*cmd):
        proc = subprocess.run(cmd, cwd=out, env=env, encoding="utf-8", stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=600)
        require(proc.returncode == 0, f"Failed: {' '.join(cmd)}\n{proc.stdout[-4000:]}")
        return proc.stdout

    def write(name, data):
        with (out / name).open("xb") as f:
            f.write(data)

    def replay_lean(module, data, expected):
        write(module + ".lean", data)
        log = run("lean", "-j2", "--trust=0", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean")
        rows = REPORT.findall(log)
        require("sorryAx" not in log and [n for n, _ in rows] == expected,
                f"Unexpected Lean reports for {module}\n{log[-1600:]}")
        for name, deps in rows:
            require(not deps or set(deps.split(", ")) <= LEAN_AXIOMS, f"Unexpected assumptions of {name}: {deps}")
        require("replaying " + module in run("leanchecker", "--verbose", module), f"Missing replay: {module}")
        if module in TARGETS:
            print(log, end="")
        print(f"PASS {module}.lean, {len(rows)} reports and kernel replay", flush=True)

    def replay_rocq(module, data, expected):
        write(module + ".v", data)
        log = run("rocq", "c", module + ".v")
        print(log, end="")
        blocks = log.split("Axioms:")[1:]
        require(len(blocks) == len(expected), f"Unexpected Rocq report count for {module}")
        for name, block in zip(expected, blocks):
            deps = re.findall(r"^([\w.]+)\s*:", block, re.M)
            require(sorted(deps) == sorted(ROCQ_AXIOMS), f"Unexpected assumptions of {name}: {deps}")
        run("rocqchk", "-silent", module)
        print(f"PASS {module}.v, {len(blocks)} reports and kernel replay", flush=True)

    require(run("lean", "--githash").strip() == LEAN, "Use Lean 4.36.0")
    version = run("rocq", "--version").strip()
    require("version 9.3.1" in version, "Use Rocq 9.3.1")
    print(run("lean", "--version").strip(), version, sep="\n", flush=True)
    if args.prepared:
        for module in parents:
            require(any((Path(d) / (module + ".olean")).is_file() for d in supplied),
                    f"Missing --prepared client on LEAN_PATH: {module}")
        print("Prepared mode trusts 86 existing client objects after checking their sources.")
    else:
        for module, (data, names) in parents.items():
            replay_lean(module, data, names)
    for name, digest in PINS.items():
        print(name, digest)
    for module, names in TARGETS.items():
        replay_lean(module, sources[module + ".lean"], ["Difference." + n for n in names])
        if module in PAIRED:
            replay_rocq(module, sources[module + ".v"], names)
    print("PASS leanchecker and rocqchk, 21 Lean reports including 12 corresponding Rocq results")


if __name__ == "__main__":
    main()
