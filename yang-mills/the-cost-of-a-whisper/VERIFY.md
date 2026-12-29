# Verification and credit

[Start](README.md) · [Physics](HISTORY.md) · [Proof guide](PROOF.md)

## Repeat locally

Open [Between ticks](https://grativy6.github.io/peer-review/yang-mills/the-cost-of-a-whisper/explore.html) in a browser or open explore.html in the download. In the unpacked directory run `python3 -B verify.py` with Python 3.11 or later. It checks the file list and hashes and runs the exact controls without a network. The graph is for intuition. Its whole-second comparisons use rational arithmetic.

Use the compiled [Shabir, Gunara and Faizal release v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), revision 146. Use Lean 4.36.0 with Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The [prior guide](https://github.com/Grativy6/peer-review/blob/56c07eef3e0e68046b8005f3a4c09b05cabc8641/yang-mills/one-more-tick/VERIFY.md) covers preparation. The two earlier client directories are in [the public checkout at 56c07ee](https://github.com/Grativy6/peer-review/tree/56c07eef3e0e68046b8005f3a4c09b05cabc8641/yang-mills).

From the compiled upstream Lean project root, set absolute paths and run the following in Bash. The cache step only needs a network for missing dependencies and can be skipped if they are present.

```sh
study=/absolute/path/to/whisper-cost
previous=/absolute/path/to/peer-review/yang-mills
mapfile -t imports < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["mathlib"], sep="\n")' "$study/inventory.json")
lake exe cache get "${imports[@]}"
lake env python3 -B "$study/verify.py" --lean --project "$PWD" \
  --tick "$previous/one-more-tick" --quiet "$previous/the-quiet-grid"
```

The [inventory](inventory.json) pins 399 release source files, their dependency manifest and the client sources. The runner reuses the existing compiled release and checks the Lean compiler commit. It builds eleven One More Tick modules, five Quiet Grid modules and sixteen new modules into a fresh temporary directory, checking the printed names, allowed axioms and Lean kernel replay. The 76 new reports use subsets of propext, Classical.choice and Quot.sound. This is a client replay against prepared dependencies. It does not rebuild all of Mathlib or the original release. The archive digests are integrity checks, with no signature or authority claim.

## Coverage

| Module | Reports | Checked claim |
|---|---:|---|
| [FirstPositive](FirstPositive.lean) | 2 | Nonzero heat vector and connected return |
| [WitnessPrice](WitnessPrice.lean) | 4 | Transfer after two ticks and a necessary norm bound |
| [MatchingCost](MatchingCost.lean) | 2 | A live matched test, also with earlier finite readings |
| [FilterTail](FilterTail.lean) | 7 | Resolving the tail by density and telescoping |
| [LagBound](LagBound.lean) | 4 | Time rounding and continuity away from zero |
| [FilterMoments](FilterMoments.lean) | 8 | Measurable filter weights and the error split |
| [NoFlash](NoFlash.lean) | 4 | Changing spaces and arbitrary shrinking intervals |
| [ThreeReadings](ThreeReadings.lean) | 4 | Finite companion bound and a three-time theorem |
| [PhysicalCap](PhysicalCap.lean) | 4 | Dense cap and the release's physical conclusion |
| [ResidualSample](ResidualSample.lean) | 4 | Square-root control and cofinal tests |
| [ResidualCriterion](ResidualCriterion.lean) | 3 | Equivalence with time zero and first-tick consequence |
| [WilsonCriterion](WilsonCriterion.lean) | 3 | Actual torus construction, conditional equivalence and failure |
| [PositiveTimes](PositiveTimes.lean) | 6 | Ceiling samples at one and two, fixed witness and cost |
| [QuietCost](QuietCost.lean) | 7 | Finite certificate, sums, price and fast subspace |
| [LoopBudget](LoopBudget.lean) | 10 | Scalar angular and graph bounds, given their inputs |
| [StarCost](StarCost.lean) | 4 | Dependent density steps, reciprocal and correlation costs |

The physical setup and source theorem conventions are credited to the [paper and its appendices](https://arxiv.org/pdf/2612.30552v1) and the cited Lean release. The angular identities, hidden-link disintegration, gauge support decomposition, sharp lower construction, interpolation family and discussion of scale are mathematical arguments in the notes. They are not a complete Lean formalization of those steps.

## Finite checks

[check.py](check.py) checks exact moments and the first discrepancy on 162 pairs, 23 reversible examples, 62 companion controls and twelve four-dimensional geometries. [loops.py](loops.py) checks rational enclosures from the Bessel recurrence for 310 order and tilt choices, five sign-group examples, 240 size counts and the explicit example. The sign tests have a different group from SU(2). They check the support logic. The Bessel checks start with the proven analytic bounds at high order. None of these finite runs is an infinite-volume verification.
