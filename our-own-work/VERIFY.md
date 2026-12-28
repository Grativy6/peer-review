# Replay Review 18

[Review](README.md) · [Source versions](sources.json) · [Observed results](examples.json)

## Start with Python

Unpack the ZIP and run from this directory using Python 3.11 or later, with assertions enabled.

`python3 -B check.py`

The default command checks the supplied file digests and runs the deterministic finite controls. It uses the standard library. It writes temporary result files only. No external service, private data or project checkout is needed. If you use a Git checkout that changes line endings, use the ZIP to check exact release bytes.

| File | What it checks |
|---|---|
| [invariants.py](checks/invariants.py) | All eight GOLD rounding choices, lattice counts through 10,000, cube, Euler examples, sorting, compressed operator examples |
| [crosschecks.py](checks/crosschecks.py) | Finite refinement and label sufficiency, CHARTER polynomial identities, event census, deletion and recurrence controls |
| [fixtures.py](checks/fixtures.py) | 64 local fixtures for continuation, association and nested costs |
| [promotion.py](checks/promotion.py) | Optional transaction and interruption tests |

The two experiments also work offline. Open `gold.html` or `threshold.html` directly.

For the optional experiment run `python3 -B check.py --transactions`. This creates temporary SQLite databases, launches local writer processes and deliberately exits database workers at five selected points. It exercises twelve races and twelve rejection cases. No existing database or external action is involved. Scheduling and winner identity are allowed to vary.

## Lean 4.32.1

Five files need only Mathlib. The [sixth](proofs/Review18.lean) imports the actual B1–B3 definitions from [PAL Lean Audit](https://github.com/Grativy6/PAL-Lean-Audit/tree/81eeea6a15d571b58b1434f875ce89aa3aee685e). Use a separate checkout of that revision with the supplied manifest. The Mathlib commit is [520045a](https://github.com/leanprover-community/mathlib4/tree/520045ab14e26149ee970e2e617ca04b09bde5d6).

```sh
# From this review directory, in a shell with Lean and Lake available
review="$PWD"
git clone https://github.com/Grativy6/PAL-Lean-Audit.git ../pal-review18
cd ../pal-review18
git checkout --detach 81eeea6a15d571b58b1434f875ce89aa3aee685e
lake exe cache get
lake build Experiments.Pal24Continuation Experiments.Pal24SourcePath Experiments.Pal24NestedAccount
lake env python3 -B "$review/check.py" --lean
```

Use a fresh checkout path for the example. If you already have the pinned dependency build, reuse it from the final line. The client checks source digests first, compiles to a temporary directory, inspects all printed axiom sets, and asks the bundled `leanchecker` to replay each target. The toolchain and allowed axiom names are fixed. The list is `propext`, `Quot.sound` and `Classical.choice`. The bundled checker and compiler share a toolchain.

| Module | Reports | Main check |
|---|---:|---|
| [GoldenResidual](proofs/GoldenResidual.lean) | 8 | Injectivity for any integral correction under an irrational slope, converse for nearest-axis coding, finite-output limit |
| [Cadence](proofs/Cadence.lean) | 6 | Pair count, distortion and lag reversal |
| [Bracket](proofs/Bracket.lean) | 12 | Exact bracket, right-gap equivalence, sufficiency and sharpness |
| [Carrier](proofs/Carrier.lean) | 8 | Separate transport criterion and counterexamples |
| [Carry](proofs/Carry.lean) | 5 | Partial residual loss and a compositional repair |
| [Review18](proofs/Review18.lean) | 17 | Continuation, all two-event splits and an ownership-preserving projection |

The published-archive and full software replays described in [editions](editions.md) and [software findings](replay.md) are separate observations. They require their own upstream packages. This runner does not recreate those releases or label a successful local comparison as a new author decision.
