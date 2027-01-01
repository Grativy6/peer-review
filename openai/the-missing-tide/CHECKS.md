# What the two kernels checked

[Review 22](README.md) · [The repair](REPAIR.md) · [The encounter](ENCOUNTER.md)

Lean 4.36.0 with matching Mathlib and Rocq 9.3.1 with Stdlib. Our local replay checked 32 paired declarations, using prepared dependencies. It does not test a fresh installation. The two developments share the mathematical design. Pairing reports by name and order helps compare statements. It cannot establish semantic equivalence by itself.

| Proofs | What to inspect |
|---|---|
| [Tidal.lean](Tidal.lean) · [Tidal.v](Tidal.v) | 10 pairs. Square-law quadratic coefficient, two axes, inversion, realizable geometry, radial records, the split, four yaws, calibrated response, blind cone and removal of a known term. |
| [Nodes.lean](Nodes.lean) · [Nodes.v](Nodes.v) | 4 pairs. Eliminate a node, prove the zero kernel, recover weights, then prove uniqueness of all inverse squared radii given the band equations over a commutative ring without zero divisors. |
| [Slot.lean](Slot.lean) · [Slot.v](Slot.v) | 9 pairs. Cubic coefficient, two angular contrasts, change of observable, a two-derivative control, four-derivative rejection, calibrated projection, its perturbation bound and a separation estimate from two Lipschitz bounds. |
| [Tilt.lean](Tilt.lean) · [Tilt.v](Tilt.v) | 3 pairs. Invert the signed height readings at nonzero gain, realize arbitrary displacements above the lower bounds and characterize which silent differences matter. |
| [Finite.lean](Finite.lean) · [Finite.v](Finite.v) | 6 pairs. The signed Pascal row, discrete product rule, degree drop, positive-node sum, cancellation and first nonzero moment. |

The formal input to **Nodes.band** is equality of the band equations at known nodes with nonzero weights and nonzero scales. The identification with the Taylor coefficients of the potential, the separation of the high nodes and the geometric reflection interpretation are on paper. **Slot.patch** takes the error inequalities as hypotheses. It does not produce them from the Newtonian flow. The order-four transfer through the paper’s machinery is an analytic argument for review.

## Replay

On a shell where the pinned tools are active and Mathlib's build paths are on LEAN_PATH, run the following from this directory. Python 3 uses only the standard library.

```sh
python3 -B replay.py
python3 -B check.py
python3 -B tilt_check.py
```

[replay.py](replay.py) copies the six sources into a fresh, temporary build directory. It requires Lean's pinned git hash, compiles at trust zero with warnings treated as errors, runs leanchecker, compiles with rocq c, and runs rocqchk. It compares the printed assumption reports with the expected names and permitted dependencies. The observed Lean dependencies are drawn from propext, Classical.choice and Quot.sound. The Rocq polynomial and signed-height inversion results are closed. The real results use the standard real construction with ClassicalDedekindReals.sig_forall_dec and dependent functional extensionality. No custom axioms were added.

[check.py](check.py) independently uses a recurrence from the differential equation of the inverse square root. It checked 1,650 coefficient pairs, nine shorter-prefix controls and an equal-mass-multiset contrast. Using exact rational Taylor coefficients in yaw on centered, collinear test triples, it checked 459 filter cases including a vanishing first harmonic. In 270 cases the unfiltered first two derivatives failed the proposed square scaling. This is a deterministic test grid, with no claim about frequencies in nature.

[tilt_check.py](tilt_check.py) tests the sharp examples for one through twelve stars by computing every rotating component through the proposed cutoff. The 120 trials include both zero-gain geometries. The signed-height coefficient extraction and the real dimension count are pencil arguments. [Kernel reports](replay.txt) · [Exact output](checks.txt) · [Five source digests](sources.json) · [Packet hashes](SHA256SUMS).

The [offline exhibit](https://grativy6.github.io/peer-review/openai/the-missing-tide/explore.html) draws the single-source circle, a single-ray cubic contrast and the alternating two-sky experiment. It uses floating point for display. The exact tests and formal algebra stand on their own.
