# Five bodies and one extra observation

[Closing review](../CLOSING.md) · [Initial conditions](Triangle.md) · [Shape test](Shape.md) · [Torque test](Torque.md) · [Download evidence](https://github.com/Grativy6/peer-review/raw/refs/heads/main/openai/the-missing-tide/compass.zip)

This is a supplementary calculation for Review 22 by Chris Pang with Hearthline, 1 January 2027. Our question arose because [Paper III supplies a sign in advance](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L840-L850). If we give ourselves a **different measurement**, can the inner group of three bodies distinguish two candidate skies?

## What the three bodies experience

Start with an isosceles triangle. Its equal arms begin changing length. The same arm grows faster in both worlds. The distinction is in whether the difference gathers speed or loses it.

The worlds agree on all of the following at the start.

* The inner positions and velocities relative to the triple’s center, including the direction of its angular momentum.
* The five masses, total energy, total linear momentum and total angular momentum in the center-of-mass frame.
* Every highest harmonic of the exterior straight-path data, including the full time dependence of those test functions.

We reflect the initial position of one exterior body while holding the prepared triangle fixed. In one state the difference of the squared arm lengths has positive second derivative. In the other it has negative second derivative. The [derivation](Triangle.md) uses Newton’s pair forces at the initial instant. A reflection of **the entire experiment** would preserve all lengths, so this observation cannot assign absolute handedness.

## What would an observer have to record?

| Extra observation | Information supplied | Limit |
|---|---|---|
| [Two arm lengths](Triangle.md) at equal time steps | The sign of the second difference separates the candidates for sufficiently short steps. | Requires comparable time intervals. |
| [Three side lengths](Shape.md) at four specified stages of change | For a range of initial speeds, the short side as a function of arm imbalance distinguishes the candidates. | Requires recognizing the stages in order. One faster control defeats this sign test. |
| [Change in the pole](Torque.md) in a separate planar configuration | Two independent torque contributions allow recovery of two signed heights. | Requires a reference for comparing the pole at different instants. |

These are initial-value tests, with no assertion that Paper III’s apparatus provides any of the three extra measurements. The two candidates have different prescribed signs and are outside a single fixed choice of settings. Neither a counterexample to the paper’s uniqueness theorem nor an implementation of a new gate follows from this calculation.

## Replay

Use Python 3 without optimization. The first three commands need only the standard library. The last also needs Lean 4.36.0, matching compiled Mathlib on LEAN_PATH, leanchecker, Rocq 9.3.1 with Stdlib, and rocqchk. We reused installed dependencies.

~~~sh
python3 -B check.py
python3 -B shape_check.py
python3 -B torque_check.py
python3 -B replay.py
~~~

[check.py](check.py) verifies the initial data, conserved totals, straight-path records and second derivatives on 72 pairs. [shape_check.py](shape_check.py) calculates derivatives from the ten force pairs and their rates of change at eight initial states, including the similarity and failure controls. Both scripts use rational bounds. [torque_check.py](torque_check.py) uses floating-point arithmetic in eight tests. [Recorded outputs](calculations.txt)

[Compass.lean](Compass.lean) and [Compass.v](Compass.v) check the reflection and equality logic, selected identities for the initial data, the arm response, a strict inequality and a two-column linear solve. [Shape.lean](Shape.lean) and [Shape.v](Shape.v) check algebra used after differentiation, including the extra term in the ordinary ratio and the change of parameter. [replay.py](replay.py) builds both developments afresh and compares the names, order and reported dependencies. [Kernel output](replay.txt) · [File hashes](SHA256SUMS)

The five-body dynamics, the identification of the force terms with the algebra, the small-speed continuity argument and Paper III’s stability calculation in the closing review are hand arguments. The paired proof files do not certify those arguments or the original manuscripts.
