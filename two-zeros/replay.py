"""Replay against one original file from the pinned checkout, with no networking."""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PIN = "74bf4fb6455b582a1e6a3b10ef2f08a1c33b754e"
FILE = Path("Monolithic102/Formalized.lean")
SHA = "4e20f77ecc70699c6cfa58fb5095d7fd045261cc0cd3a7141f377e723e6df38a"
NAMES = {
    "RedQueen": [
        "RedQueen.discrepancy",
        "RedQueen.parameter_reading",
        "RedQueen.numerator_reading",
        "RedQueen.stationary_helper",
        "RedQueen.strict_decline",
        "RedQueen.unit_test",
        "RedQueen.bounded_equilibrium",
        "RedQueen.three_signs",
        "RedQueen.fixed_coefficients",
        "RedQueen.no_growth_reader"
    ],
    "Conversion": [
        "RedQueen.gain_correct",
        "RedQueen.pointwise_iff",
        "RedQueen.same_parameters_iff",
        "RedQueen.universal_iff",
        "RedQueen.exact_gain_iff",
        "RedQueen.accepts_gain",
        "RedQueen.exact_rate",
        "RedQueen.zero_iff",
        "RedQueen.sign_iff",
        "RedQueen.capacity_family",
        "RedQueen.tiny_cases"
    ],
    "Origin": [
        "Origin.gain_gt_one",
        "Origin.when_zero",
        "Origin.all_steps",
        "Origin.two_origins",
        "Origin.tail_no_reader",
        "Origin.origin_sound",
        "Origin.one_bit_recovers",
        "Origin.side_iff",
        "Origin.no_one_label",
        "Origin.zero_seed"
    ],
    "Reversible": [
        "Origin.Lift.mirror_twice",
        "Origin.Lift.reverse_twice",
        "Origin.Lift.reverses",
        "Origin.Lift.sharp_trajectory",
        "Origin.Lift.projects",
        "Origin.Lift.need_bit",
        "Origin.Lift.no_hidden_all",
        "Origin.Lift.lift_for_seed"
    ],
    "Limits": [
        "Origin.Lift.finite_implies_no_return",
        "Origin.Lift.iff_finite",
        "Origin.Lift.discontinuous",
        "Origin.Lift.no_continuous_lift",
        "Origin.Lift.band_needs_infinite",
        "Origin.Lift.zero_display",
        "Origin.Lift.last_flag_fails"
    ],
    "Experiment": [
        "Origin.Experiment.cutoff",
        "Origin.Experiment.probe",
        "Origin.Experiment.intervene_from_same_start",
        "Origin.Experiment.later_seed_invisible",
        "Origin.Experiment.no_adaptive_rescue",
        "Origin.Experiment.unknown_seed",
        "Origin.Experiment.one_tag_per_source"
    ],
    "Check": [
        "Visitor.golden_collision",
        "Visitor.more_history_is_useless",
        "Visitor.both_flags",
        "Visitor.seed2",
        "Visitor.delayed",
        "Visitor.two_sided",
        "Visitor.phase_periodic",
        "Visitor.display_threshold",
        "Visitor.test_noisy_input",
        "Visitor.joint"
    ]
}


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def replay(project, queen_only):
    selected = ["RedQueen", "Conversion"] if queen_only else list(NAMES)
    source = (project/FILE).read_bytes()
    check(sha256(source).hexdigest() == SHA, "wrong Formalized.lean or line endings")
    print("Source", PIN, str(FILE), SHA)
    paths = [Path(s).resolve() for s in os.environ.get("LEAN_PATH","").split(os.pathsep) if s]
    with TemporaryDirectory(prefix="two-zeros-") as td:
        wd = Path(td)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([td]+list(map(str,paths))))

        def run(*args):
            p = subprocess.run(["lean", *args], cwd=wd, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(p.stdout, end="")
            p.check_returncode()
            return p.stdout

        check("version 4.19.0," in run("--version"), "use Lean 4.19.0")
        (wd/FILE).parent.mkdir()
        (wd/FILE).write_bytes(source)
        flags = ["-j2", "-DwarningAsError=true", "-R", "."]
        run(*flags, "-o", str(FILE.with_suffix(".olean")), str(FILE))
        for module in selected:
            file = module+".lean"
            data = (HERE/file).read_bytes()
            print(file, sha256(data).hexdigest())
            (wd/file).write_bytes(data)
            out=run(*flags, "-o", module+".olean", file)
            reports = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", out, re.M)
            check(sorted(n for n,_ in reports)==sorted(NAMES.get(module,[])), "reports "+module)
            for name,deps in reports:
                check(not deps or set(deps.split(", ")) <= {"propext","Classical.choice","Quot.sound"},name)
    print("PASS.", sum(len(NAMES[m]) for m in selected), "dependency reports.")


if __name__=="__main__":
    if len(sys.argv) not in (2,3) or (len(sys.argv)==3 and sys.argv[2]!="--queen"):
        raise SystemExit("Pass a local root of enuminous/Monolithic-102-Zoo-Lean4 at "+PIN)
    replay(Path(sys.argv[1]), len(sys.argv)==3)
