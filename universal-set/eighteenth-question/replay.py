"""Rebuild the review against pinned local sources and a prepared Mathlib.
No network, builds in temporary directories. Only run with trusted sources.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
PINS = {
    "Direct/Syntax": "10c930cc474c61644e3dfcd1d54e7b4054b94c16a14c13023435ff553b181f5c",
    "Direct/Binders": "7bcbfd9c5959c572d71a1680d802bf90c83034c5c93c226ba5a1d0ca6ceb9317",
    "Boffa/NewFoundations": "7d15252ccf4754106eb3113c6f5072da3e79ac0dcd831ff762f328a875008dbf",
}
CLIENTS = ["Grid", "Corner", "Count", "Interview", "TranscriptCount", "Sealed", "Audit", "Result"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args, where, env):
    p = subprocess.run(args, cwd=where, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True, check=False)
    if p.stdout:
        print(p.stdout, end="", flush=True)
    if p.returncode or "declaration uses" in p.stdout:
        raise SystemExit("Lean failed on " + args[-1])
    return p.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("direct", type=Path, nargs="?", help="parent of the Direct directory")
    parser.add_argument("--boffa", type=Path, help="parent of the Boffa directory")
    parser.add_argument("--lib", type=Path, help="fresh Boffa output from the 17A builder")
    parser.add_argument("--strip", action="store_true", help="only the independent 4.34.1 sine file")
    args = parser.parse_args()
    if args.strip:
        if args.direct or args.boffa or args.lib:
            parser.error("strip uses a separate toolchain")
    elif not args.direct or bool(args.boffa) != bool(args.lib):
        parser.error("supply Direct sources and optionally both --boffa and --lib")
    env = os.environ.copy()
    expected = "4.34.1" if args.strip else "4.19.0"
    if "version " + expected + "," not in run(["lean", "--version"], HERE, env):
        raise SystemExit("Use Lean " + expected)
    paths = [str(Path(x).resolve()) for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
    with TemporaryDirectory(prefix="arrows-") as tmp:
        if args.lib:
            lib = args.lib.resolve(strict=True)
            if not (lib / "Boffa/NewFoundations.olean").is_file():
                raise SystemExit("Missing compiled Boffa imports")
            paths.insert(0, str(lib))
        env["LEAN_PATH"] = os.pathsep.join([tmp]+paths)
        queue = []
        if not args.strip:
            for name, digest in PINS.items():
                root = args.boffa if name.startswith("Boffa") else args.direct
                if not root:
                    continue
                f = root / (name + ".lean")
                if sha256(f.read_bytes()).hexdigest() != digest:
                    raise SystemExit("Unexpected source bytes for " + name)
                if name.startswith("Direct"):
                    queue.append((name, root.resolve()))
        modules = ["Strip"] if args.strip else CLIENTS + (["Both"] if args.boffa else [])
        outputs = {}
        for name, root in queue + [(x, HERE) for x in modules]:
            target = Path(tmp) / (name + ".olean")
            target.parent.mkdir(exist_ok=True, parents=True)
            print("Checking", name, flush=True)
            outputs[name] = run(["lean", "-j2", "--trust=0", "-DwarningAsError=true",
                                "-o", str(target), name + ".lean"], root, env)
            if not target.is_file():
                raise SystemExit("No output for " + name)
        reports = {"Corner": 4, "TranscriptCount": 7, "Result": 12, "Both": 4, "Strip": 4}
        for name, number in reports.items():
            if name not in outputs:
                continue
            deps = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", outputs[name])
            if len(deps) != number or any(set(x.split(", ")) - ALLOWED for x in deps):
                raise SystemExit("Unexpected axiom report in " + name)
        if not args.strip:
            observed = outputs["Result"].splitlines()[:4]
            if observed != ["(true, 17, true, true)", "(true, 18, true, true)",
                            "(true, 18, true, true)", "(false, 18, true, false)"]:
                raise SystemExit("Unexpected reader output")
        print("OK", *modules)


if __name__ == "__main__":
    main()
