# Reading and replaying the review

[Review](README.md) · [Proofs](PROOFS.md) · [Experiment](https://grativy6.github.io/peer-review/first-digit/explore.html)

## Source trail

* A. M. Turing, [*On Computable Numbers, with an Application to the Entscheidungsproblem*](https://doi.org/10.1112/plms/s2-42.1.230), Proceedings of the London Mathematical Society (2) 42, 230–265. See the [binary convention on p. 233](https://theory.stanford.edu/~trevisan/cs103-14/turing.pdf#page=4), §8 on decision problems and [§10 (viii) on convergence](https://theory.stanford.edu/~trevisan/cs103-14/turing.pdf#page=27). Stanford scan, SHA-256 `a126650c315e998ba96ea8248a60bde0afe60fec3e810acfc2b6c70d3b0e9f36`.
* Turing, [*On Computable Numbers, with an Application to the Entscheidungsproblem. A Correction*](https://doi.org/10.1112/plms/s2-43.6.544), (2) 43, 544–546. Our focus starts in the lower half of [p. 545](https://uvatoc.github.io/docs/bugfix.pdf#page=2) with (A) and (B). The change to signed terms and the footnote crediting Brouwer are on [p. 546](https://uvatoc.github.io/docs/bugfix.pdf#page=3). UVA copy, SHA-256 `fd0697ad1d61f894b8b77f3fafc3d833798b43604e6d6810c91bc5e1e0c9b4cf`. We leave the separate logical correction earlier in the paper aside.
* For historical context see Jeremy Avigad and Vasco Brattka, [*Computability and analysis: the legacy of Alan Turing*](https://arxiv.org/pdf/1206.3431v2#page=8), p. 8. Joel David Hamkins [explains a related recursion-theorem argument for addition](https://jdh.hamkins.org/alan-turing-on-computable-numbers/). The obstruction to uniform digit extraction and the overlapping-interval repair have a history. No priority claim is made here.

## Quick checks

Open [the experiment](https://grativy6.github.io/peer-review/first-digit/explore.html) in a browser with JavaScript and BigInt. Everything runs locally. The ruler magnifies the last interval. It shows a possible continuation in each direction, with the new midpoint still inside all the earlier reports. The signed display uses just the current report with header zero.

From this directory, run the independent finite tests with Python 3. No other packages are needed.

~~~sh
python3 -B check.py
~~~

[check.py](check.py) uses fractions. Expect 200 widths, 400 continuations and 34,945 intermediate containment checks. At 100 reports it compares the tape in Lean with the midpoint choices and checks the replacement suffix. It also sums every word of lengths 1 through 12, 8,190 words in all. At each depth the minimum overlap of adjacent sorted ranges equals the predicted guarantee. A slightly wider window is checked against every word.

Separate offline browser tests exercised both buttons, reset and the signed output at each slider position at 320, 390 and 1080 pixels. They compared both tapes to the packed bits and suffixes in [Tape.lean](Tape.lean). These are finite implementation checks.

## Formal replay

Use a prebuilt [Mathlib checkout at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and Lean 4.33.1. From that project’s root run

~~~sh
lake env python3 -B /absolute/path/to/first-digit/replay.py
~~~

Optionally append `--second /absolute/path/to/lean4lean` for a second checker. [replay.py](replay.py) copies the local Lean sources into a fresh temporary directory, builds in dependency order with warnings as errors, checks the named axiom reports and replays each proof module with `leanchecker`. No network fetch is part of the script.

| File | What to check |
| --- | --- |
| [Programs](Programs.lean) | A computable family of program descriptions, valid dyadic bounds, impossibility with a fixed convention at half |
| [Fork](Fork.lean) | The mirrored family, validity, impossibility of a partial reader or compiler even with either answer allowed at half |
| [Split](Split.lean) | Necessary and sufficient two-choice diameter bound for all small subintervals |
| [Tails](Tails.lean) | Midpoint rule, geometric tail, first gap and exact uniform width threshold |
| [Bridge](Bridge.lean) | Rational selection from interval endpoints, header and convergence, two-sided finite ambiguity |
| [Finish](Finish.lean) | Infinite extensions, sharp common-prefix theorem, 174 versus 175 |
| [Tape](Tape.lean) | Integer containment test, two explicit tapes, impossibility at 177 |
| [Gap](Gap.lean) | The sharp two-sign loss bound and the four-sign witness |
| [Check](Check.lean) | Fourteen importing examples including a short rational execution |

Local replay used the installed toolchain and built dependencies. Lean’s checker replayed eight modules. Lean4Lean at revision `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3` checked 204 declarations. All 52 named reports used only a subset of `propext`, `Classical.choice` and `Quot.sound`.

## How far the formal claims go

* The negative tests use Mathlib’s [halting theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Computability/Halting.lean#L65-L68) and [fixed-point theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Computability/PartrecCode.lean#L1024-L1031). Evaluator fuel replaces tape time. Report codes encode the stage, presence of a hit and first hit index, with the optional result in the mirrored case. Arithmetic gives the two endpoints. No simulation of Turing’s original instruction table is assumed.
* In the fixed-convention test, true means below half, hence first bit zero. The contradiction works for any computable preprocessing. The separate description theorem supplies an actual family of valid inputs. In the mirrored test, output zero selects the lower half and any nonzero output the upper half. A successful binary printer would meet this weaker requirement.
* The positive result proves convergence of a rational digit procedure for a given enclosed real. The classical existence argument, assembly of Turing’s unary header and compilation into a particular machine language are explained mathematically where needed. The Lean result does not construct that compiler. The browser uses its own implementation of the midpoint rule.
* The 174 guarantee ranges over the whole residual domain with fixed header. The 176 maximum concerns one closed window. Neither measures the number of independent bits learned. The tolerance rule in the two-choice bound is a design assumption introduced here.
