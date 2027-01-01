# The First Tick · Proof map

[Play](https://grativy6.github.io/peer-review/yang-mills/the-first-tick/explore.html) · [Study](README.md) · [Pencil proof](PROOF.md) · [Numbers](NUMBERS.md) · [Source checks](SOURCES.md) · [Verification](VERIFY.md)

31 December 2026. Chris Pang set the question. Hearthline in APCI prepared the study. One Hearthline Spark supplied the single-face dissemination idea and checked the tile route. Two others checked the trace argument and main pencil proof. A fourth drafted the paired Passage files. APCI reviewed and replayed the sources, developed the two-sided estimate, moment profile, clock argument, arithmetic and controls. These are internal AI-assisted checks. Another Spark adapted the public replay runner. Independent review is welcome.

## What to inspect

| Route | Coverage |
|---|---|
| [Passage.lean](Passage.lean) · [Passage.v](Passage.v) | window, finite_window, uniform, moving, first_tick. Nonnegative decreasing returns converging at every fixed lag to a fading profile give uniform absolute convergence and zero at any diverging lag. |
| [Modes.lean](Modes.lean) · [Modes.v](Modes.v) | falling, first, floor_sum, tail, normalized. Scalar estimates for the mixture and a bound on normalization error. |
| [Clock.lean](Clock.lean) | integrable, mode_pos, decreasing, one, fades, clock, first_crossing, physical. Integrates the mode inequalities over any supplied probability space with measurable retention in [0,1], and carries fixed-lag convergence to physical separation and the first whole-tick crossing. |
| [Recover.lean](Recover.lean) | one, nearby, return_error. Relative norm approximation controls the error of normalized returns for every real Hilbert-space contraction. |

21 Lean reports including 10 Rocq counterparts. Pairing by reading and checking target lists. No upstream Yang–Mills theorem is imported. The interacting weak-coupling input, Fourier identification, fractional interpolation and numerical error proofs are hand arguments. The integer programs check finite comparisons. The browser is a numerical illustration.

## Unresolved

Independent review of the analytic comparison and sharp numerical constants. Whether a physically sized or positively prepared observable sees a common positive mass scale remains open. The half time refers to a normalized autocorrelation of a shrinking plaquette.
