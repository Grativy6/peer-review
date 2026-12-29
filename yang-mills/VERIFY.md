# Replay · Two times and every door

[Desk](MAP.md) · [Original HTML](https://grativy6.github.io/peer-review/yang-mills/The-Tenth-Room.html) · [Companion](https://grativy6.github.io/peer-review/yang-mills/Every-Door.html) · [Sources](SOURCES.md)

Open either HTML file directly in a browser. The bundle works offline. The original is the file supplied by Chris, SHA-256 `e9ce2fb6c28a4248f7a98618cfe9e8ce2de34df6b1512a6bdf88fd17ffa13cc9`.

## Integer and rational checks

Run `python3 -B verify.py` from an unpacked copy with Python 3.11 or later. This checks the file hashes and runs [check.py](check.py). To retain the small observed table, use `python3 -B check.py new.json`.

- The one-room check covers every length 1 through 256. The infinite count at the first distinct tick is compared with the Catalan number from reflection at the left wall.
- The prefix check covers all 2,080 pairs with $1\le r\le k\le64$. Starting in room $r$, the test reads every destination $j\le r$ through tick $2(k+1-r)$. Symmetry gives the transpose. Tests at smaller starting indices cover all remaining entries for at least that many ticks. Truncation at $k+1$ suffices for these returns, since a visit to $k+2$ and return to the prefix would take at least two more ticks. The two hidden-norm counts are checked at the first outbound time.
- Rational matrix multiplication checks the three four-state transfers at 101 parameters from 0 to 1 in hundredths. The endpoint is a limiting control. No physical simulation is performed.

## Lean

Use Lean 4.32.1 and [Mathlib 520045ab](https://github.com/leanprover-community/mathlib4/tree/520045ab14e26149ee970e2e617ca04b09bde5d6). With a matching Mathlib environment, run `lake env python3 -B /absolute/path/to/yang-mills/verify.py --lean` from that Mathlib checkout. A clean setup in a new directory can use

```sh
desk="$PWD"
git clone --branch v4.32.1 --depth=1 https://github.com/leanprover-community/mathlib4.git ../mathlib-two-times
cd ../mathlib-two-times
test "$(git rev-parse HEAD)" = 520045ab14e26149ee970e2e617ca04b09bde5d6 || exit 1
lake exe cache get
lake env python3 -B "$desk/verify.py" --lean
```

The runner elaborates the five files in order, inspects 34 dependency reports and invokes the bundled Lean kernel checker for each module. The only permitted axioms are propext, Classical.choice and Quot.sound.

| Module | Reports | Boundary |
|---|---:|---|
| [TwoTimes](TwoTimes.lean) | 5 | Real inner-product forms, the second moment, comparison under a cap and the scalar implication |
| [ThirdTime](ThirdTime.lean) | 3 | Third projected residual, sufficiency by completing squares and nesting |
| [FourStates](FourStates.lean) | 14 | Coordinate maps, stochastic coefficients, form estimates, the slow eigenvector and second reading |
| [HiddenExchange](HiddenExchange.lean) | 7 | Identical first two compressions, changed third moment and a good energy interval |
| [Window](Window.lean) | 5 | Finite-sum sine recurrence, positive normalization, adjacent overlap, translation and localized inequality |

The infinite-dimensional window interpretation, sharpness construction, spectral calculus, physical dictionary and original hallway path argument are hand proofs. The concrete matrix formulas are formalized in coordinates. The runner does not certify a gauge theory, calculate an actual physical mass or replay the authors’ upstream project.

