"""Check this packet, or replay Lean in the environment of the compiled Wilson release."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
INVENTORY = "ef52d17ef10381ff8590036ef4c81aaea9f09f0b953c8c973cf50b87defbb404"
SWITCHES_MANIFEST = "b38a9f84e18c5720bceb0d498e57c5bd7a1f4a86b644c16b5fbd82383f2e9d38"
RARE_MANIFEST = "52bdfd47b4144f5f08e1d826ec404d8ec6e8394d9cc3a3c0c77df5d3656d5671"
FLOOR_MANIFEST = "33a4e7ccd6d890c0111b097b7fae2501e2d9a5868ecd84cc6abed1bfa71bc940"
GROUPS = [
    ("tick", "one-more-tick"), ("whisper", "the-cost-of-a-whisper"),
    ("triangle", "the-other-triangle"), ("six", "six-routes"),
    ("clock", "the-long-clock"), ("signal", "last-signal"),
    ("turns", "both-turns"), ("room", "standing-room"),
    ("voice", "the-second-voice"), ("local", "all-at-once"),
]
SWITCHES = dict(OneDirection=11, Orbit=4, Recover=5, Slice=4, Rounds=9,
             Threshold=3, Rare=3, Moments=4, SpatialFloor=4, Survival=3)
RARE = dict(Variance=2, Optimum=2, Bonus=1, Bank=3, Center=2, Torus=2, Comparison=4, Threshold2=6)
FLOOR = dict(Walk=1, Displacement=4, Isolate=3, Square=4, Cover=3, CenterPlane=3,
             Single=2, Maximum=3, Uniform=3, Winners=6, Refinement=4, Loss=2, Ledger=4)
STUDY = dict(Peach=5, Room=4, Column=3, Trajectory=7, Windows=3, Delay=2,
             Anywhere=4, Contrast=3, Dual=2, LocalMove=2, Spin=4, Remove=4,
             Order=1, LocalBudget=1, Build=2, Part=2, Box=3, Alignment=3,
             Drift=2, Growing=3, Tail=2)
REPORT = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", re.M)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def check(path, digest):
    require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Hash mismatch: {path}")


def packet(root, modules):
    seen = set()
    for row in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = row.split("  ", 1)
        require(Path(name).name == name and name not in seen, f"Unexpected entry: {name}")
        check(root / name, digest)
        seen.add(name)
    sources = {m + ".lean" for m in modules}
    require(sources <= seen and {p.name for p in root.glob("*.lean")} == sources, "Check Lean file list")
    print(f"PASS {root.name}, {len(seen)} packet hashes, {len(sources)} Lean sources", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true", help="check packet hashes and exit")
    parser.add_argument("--project", type=Path, help="compiled Wilson release root")
    parser.add_argument("--reviews", type=Path, default=ROOT.parent, help="peer-review/yang-mills directory")
    parser.add_argument("--prepared", action="store_true", help="reuse earlier client objects from LEAN_PATH")
    args = parser.parse_args()
    if args.prepared and args.check_only:
        parser.error("--prepared needs a Lean run")
    packet(ROOT, STUDY)
    if args.check_only:
        return
    if not args.project:
        parser.error("supply --project or use --check-only")
    project, reviews = args.project.resolve(), args.reviews.resolve()
    previous = reviews / "what-the-switches-can-hear"
    check(previous / "SHA256SUMS", SWITCHES_MANIFEST)
    packet(previous, SWITCHES)
    rare = reviews / "when-the-switch-hardly-ever-matters"
    check(rare / "SHA256SUMS", RARE_MANIFEST)
    packet(rare, RARE)
    floor = reviews / "one-floor-for-every-round"
    check(floor / "SHA256SUMS", FLOOR_MANIFEST)
    packet(floor, FLOOR)
    inventory = reviews / "all-at-once/inventory.json"
    check(inventory, INVENTORY)
    pins = json.loads(inventory.read_bytes())
    lib = project / ".lake/build/lib/lean"
    check(project / "lake-manifest.json", pins["manifest"])
    for module, digest in pins["release"].items():
        check(project / (module + ".lean"), digest)
        require((lib / (module + ".olean")).is_file(), f"Build the Wilson release first: {module}")
    parents = []
    for key, folder in GROUPS:
        for module, record in pins[key].items():
            src = reviews / folder / (module + ".lean")
            check(src, record["sha256"])
            parents.append((src, record["names"]))
    print(f"PASS release pins and {len(parents)} earlier client source hashes", flush=True)

    with tempfile.TemporaryDirectory(prefix="step-") as dest:
        supplied = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([dest, str(lib), *supplied]), LEAN_NUM_THREADS="2")

        def run(*cmd):
            proc = subprocess.run(cmd, cwd=dest, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8", timeout=600)
            require(proc.returncode == 0 and "sorryAx" not in proc.stdout, proc.stdout[-3000:])
            return proc.stdout

        def compile_and_replay(src, names):
            m = src.stem
            target = Path(dest) / (m + ".olean")
            out = run("lean", "-j2", "--trust=0", "-DwarningAsError=true", "-R", str(src.parent),
                      "-o", str(target), str(src))
            rows = REPORT.findall(out)
            require([n for n, _ in rows] == names, f"Unexpected reports: {m}\n{out[-1500:]}")
            for name, axioms in rows:
                require(not axioms or set(axioms.split(", ")) <= ALLOWED, f"{name}: {axioms}")
            require(f"replaying {m}" in run("leanchecker", "--verbose", m), f"Missing replay: {m}")
            print(f"PASS {m}, {len(rows)} reports and kernel replay", flush=True)
            return out

        require(run("lean", "--githash").strip() == LEAN, "Use Lean 4.36.0")
        print(run("lean", "--version").strip(), flush=True)
        if args.prepared:
            require(supplied, "Put the earlier compiled clients on LEAN_PATH")
            print("Prepared mode trusts the 134 earlier client objects. Rebuilding the 31 predecessor modules and the 21 current modules.")
        else:
            for source, names in parents:
                compile_and_replay(source, names)
        for root, modules, ns in [(previous, SWITCHES, "Pool"), (rare, RARE, "RareResponse"),
                                  (floor, FLOOR, "SiteFloor"), (ROOT, STUDY, "AfterStep")]:
            for m, count in modules.items():
                source = root / (m + ".lean")
                namespace = "OrchardDirection" if m == "OneDirection" else ns
                names = re.findall(r"^#print axioms (\w+)$", source.read_text(encoding="utf-8"), re.M)
                require(len(set(names)) == len(names) == count, f"Check declaration list: {m}")
                print(compile_and_replay(source, [namespace + "." + n for n in names]), end="")
        print("PASS 114 predecessor reports in 31 modules and 62 new reports in 21 modules")


if __name__ == "__main__":
    main()
