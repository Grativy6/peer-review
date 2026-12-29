# Replay, sources and scope

[Overview](README.md) · [Wilson proof](MOTION.md) · [Oscillator](GAUSSIAN.md) · [Map](MAP.md)

## Reproduction

Run `python3 -B verify.py` in the unpacked directory with Python 3.11 or later for hashes and controls. Open explore.html from the ZIP or [play online](https://grativy6.github.io/peer-review/yang-mills/the-long-clock/explore.html).

Use the prepared [Shabir, Gunara and Faizal release v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), revision 146, with Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. [Setup](https://github.com/Grativy6/peer-review/blob/f1381d93e081ef5a726b6790c5a8aac04755f497/yang-mills/one-more-tick/VERIFY.md) · [Earlier clients](https://github.com/Grativy6/peer-review/tree/f1381d93e081ef5a726b6790c5a8aac04755f497/yang-mills). Use absolute paths. In Bash at the compiled project root, skip the cache command when the imports are already present.

```sh
study=/absolute/path/to/the-long-clock
previous=/absolute/path/to/peer-review/yang-mills
mapfile -t imports < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["mathlib"], sep="\n")' "$study/inventory.json")
lake exe cache get "${imports[@]}"
lake env python3 -B "$study/verify.py" --lean --project "$PWD" \
  --tick "$previous/one-more-tick" --whisper "$previous/the-cost-of-a-whisper" \
  --triangle "$previous/the-other-triangle" --six "$previous/six-routes"
```

The [inventory](inventory.json) covers 744 release source hashes, the manifest, 198 explicit Mathlib imports in the scanned closure and client hashes. A clean temporary rebuild used existing release and Mathlib dependencies, compiling 23 earlier clients at commit f1381d9 and 15 new modules. The client checks compare expected report names, reject warnings and check for axiom sets contained in propext, Classical.choice and Quot.sound. All 38 client modules passed bundled kernel replay. The count of 69 reports covers only new named results. A fresh network installation was not tested.

## What Lean checked

| File | Reports | Scope |
|---|---:|---|
| [ReturnClock](ReturnClock.lean) | 7 | Positive returns, monotone differences, rounding and the heated loss |
| [QuietCopy](QuietCopy.lean) | 3 | Two costs controlled by one loss using the earlier unpriced analytic record |
| [BatchGeometry](BatchGeometry.lean) | 7 | Summed errors and integrated velocities orthogonal at each instant |
| [SlabSpeed](SlabSpeed.lean) | 4 | Motion across a finite run of neighboring pairs and choice of width |
| [LongTest](LongTest.lean) | 5 | Rounding and finite-window comparison under the slab assumptions |
| [TwoClocks](TwoClocks.lean) | 3 | Failure at short duration and passage at the longer scale |
| [WilsonArms](WilsonArms.lean) | 3 | Stationary path law, two arms and return identity on the physical sector |
| [ArmLimit](ArmLimit.lean) | 2 | Strict individual motion and an exact uniform criterion |
| [MotionScale](MotionScale.lean) | 4 | Absolute bound, including zero input, and necessary budget |
| [WilsonRun](WilsonRun.lean) | 8 | Running SU(2) family from the release, dyadic cell and volume-first order |
| [WilsonMovement](WilsonMovement.lean) | 4 | Actual reference movement, separation, per-word theorem and sufficient test |
| [Anchor](Anchor.lean) | 5 | Polarization, prediction residual, arbitrary anchored comparison and window bound |
| [WilsonClock](WilsonClock.lean) | 4 | Conversion to the supplied bare coupling and necessary duration |
| [RunningLimit](RunningLimit.lean) | 4 | Uniform short-duration obstruction over every compatible volume |
| [Oscillator](Oscillator.lean) | 6 | Rescaling and limits of the Gaussian scalar formula |

## Self-review

The target was a common nonzero relative squared motion of the heated signals under the controlled update from [Six Routes](https://github.com/Grativy6/peer-review/blob/f1381d93e081ef5a726b6790c5a8aac04755f497/yang-mills/six-routes/UPDATE.md). The test allowed an isolated pair or a larger stationary system. The added whole-slab assumptions are essential. The old duration fails for a joint update of sufficiently many disjoint pairs with the velocity control stated in Joint and Slab. The original isolated-pair question stays open. A shared-anchor comparison has a strictly positive limiting response per live matched word. The common response needed on a dense family is conditional on further estimates.

The family, path observations, operator comparisons, normalized energy estimates and limiting implications are checked as stated. The physical embedding of the analytic bridge, the construction of a specific auxiliary Hamiltonian trajectory with the required laws, and the Gaussian Fourier representation are written arguments. No result here constructs a matched field or verifies a positive physical mass gap. The controls neither supply the analytic inputs nor simulate a Wilson ensemble.

## Prior work and checks

- A. Shabir, B. E. Gunara and M. Faizal, [Spectral Convergence and Continuum Gap Persistence in Yang-Mills Theory, v1](https://arxiv.org/abs/2612.30552v1), 18 December 2026. Checked the [scale convention](https://arxiv.org/pdf/2612.30552v1#page=15), [remaining physical obligations](https://arxiv.org/pdf/2612.30552v1#page=41) and [stationary comparison in Appendix U](https://arxiv.org/pdf/2612.30552v1#page=525). Their actual hypotheses and calculations in I34Wilson, Variational135, UVLeading, StationaryPair and the positive semigroup development are verified inputs through the pinned release. The subfamily used here is the dyadic fundamental SU(2) setup. The input running condition is weaker than identifying a physical field theory.
- A. Eberle and F. Lörler, [Non-reversible lifts of reversible diffusion processes and relaxation times](https://doi.org/10.1007/s00440-024-01308-x), [Example 3](https://d-nb.info/134626337X/34#page=8). The stationary Gaussian velocity calculation is an adjacent method. Equal-time orthogonality on disjoint pairs follows in the product metric by conditioning on position. No extrapolation to correlated momenta or approximate integrators is intended.
- A. D. Kennedy and B. Pendleton, [Cost of the Generalised Hybrid Monte Carlo Algorithm for Free Field Theory, §6.5](https://arxiv.org/pdf/hep-lat/0008020v1#page=23), 2000. Exponential durations and free-field mode analysis are established controls. The exact one-move observable and RMS convention here are derived in the Gaussian note. We make no priority claim about critical slowing down.

Self-review on 29 December 2026. The [finite checker](check.py) uses rational arithmetic for 129 ceiling ladders, 129 anchor couplings and 74 block-width estimates. It compares 126 direct Fourier sums with the closed form in floating point, then checks nine settings against analytic limits. These are bounded tests. The interface was exercised at four widths for 1,800 settings each. The static comparison, reference refresh, finite block estimate and frequency limit should be read with their own hypotheses.
