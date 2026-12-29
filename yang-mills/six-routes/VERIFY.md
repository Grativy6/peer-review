# Verification and attribution

[Read the result](README.md) · [Wilson calculation](WINDING.md) · [Stationary update](UPDATE.md)

## Run the checks

Use Python 3.11 or later. Run `python3 -B verify.py` in the unpacked study to check hashes and finite controls. Open explore.html in the download or [try the experiment](https://grativy6.github.io/peer-review/yang-mills/six-routes/explore.html) online.

For the Lean run, use a compiled [v1.0.0 release of Shabir, Gunara and Faizal](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), revision 146. The pin is Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. See [earlier setup instructions](https://github.com/Grativy6/peer-review/blob/410c4cce6ef94223198782a8e3854186979e3e97/yang-mills/one-more-tick/VERIFY.md). Use the [previous studies at 410c4cc](https://github.com/Grativy6/peer-review/tree/410c4cce6ef94223198782a8e3854186979e3e97/yang-mills). From the compiled upstream project root in Bash, set absolute paths. The cache command can be omitted when the dependencies are already present.

```sh
study=/absolute/path/to/six-routes
previous=/absolute/path/to/peer-review/yang-mills
mapfile -t imports < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["mathlib"], sep="\n")' "$study/inventory.json")
lake exe cache get "${imports[@]}"
lake env python3 -B "$study/verify.py" --lean --project "$PWD" \
  --tick "$previous/one-more-tick" --whisper "$previous/the-cost-of-a-whisper" \
  --triangle "$previous/the-other-triangle"
```

The [inventory](inventory.json) pins 712 release source files in the scanned closure, the manifest, 195 explicit Mathlib imports and the client sources. This run used the existing upstream build and compiled all client objects afresh in a temporary directory. Three One More Tick, ten Cost of a Whisper and seven Other Triangle prerequisites plus eighteen new modules passed kernel replay. All 71 new named reports used subsets of propext, Classical.choice and Quot.sound. The runner treats missing reports, warnings and out-of-list axioms as failures. No upstream project or existing public edition was edited. Installation from a bare machine was not tested.

## The proof boundary

| File | Reports | Claim |
|---|---:|---|
| [SixFrame](SixFrame.lean) | 2 | Welch inequality and selection after integration |
| [SixRoutes](SixRoutes.lean) | 10 | Actual Wilson winding words, real overlaps, gauge action and seam signs |
| [Travel](Travel.lean) | 3 | Path comparison in the authors’ metric |
| [TorusTrial](TorusTrial.lean) | 3 | Centering, small energy and variance on the stationary slice |
| [SameStep](SameStep.lean) | 6 | Transport to the gauge-invariant Haar transfer and its sign action |
| [LateFloor](LateFloor.lean) | 5 | Unconditional return floor, strictness and propagation to arbitrary heating times |
| [Obstruction](Obstruction.lean) | 6 | Cost consequence of PairScale.Certified, bad family and repeated route indices |
| [Blind](Blind.lean) | 2 | Neutral words have zero cross matrix elements, including every spectral window |
| [Edge](Edge.lean) | 4 | Centered norm and spectral edge with no area premise |
| [Schedule](Schedule.lean) | 2 | Limits and common transfer for both costs |
| [Numbers](Numbers.lean) | 5 | Rational exponential and series estimates |
| [SixConclusion](SixConclusion.lean) | 3 | Combined finite statement and an unbounded subsequence |
| [Refresh](Refresh.lean) | 4 | Tracking, movement and quantitative upper bound |
| [Steady](Steady.lean) | 2 | Late signal retention from matching at two positive times |
| [Flight](Flight.lean) | 3 | Endpoint and velocity budget, derivation of the earlier price hypothesis |
| [CostScale](CostScale.lean) | 2 | Conditional upper bound and continuum implication |
| [NoMotion](NoMotion.lean) | 3 | Why controlled moves cannot keep moving the selected global probes at fixed relative strength |
| [GaussianPrice](GaussianPrice.lean) | 6 | Gaussian equality data and bounded or divergent scaled cost |

The obstruction is a theorem about the actual finite Wilson steps and the necessary price implied by any valid certificate. Its lower bound on the return-derived price is unconditional on auxiliary data. Applying it to the variance-over-gradient functional also invokes the hand proof relating that functional to the return in The Other Triangle. The positive result assumes a bridge record, a valid stationary movement with velocity control, a relative motion lower bound and the stated continuum matching. The construction of a continuum field and the physical instance of that lower bound are absent. The exact Hamiltonian-flow explanation and the Gaussian oscillator calculation in the guide are hand arguments.

## Controls

The checker evaluates all 13,824 triples of the 24 binary tetrahedral unit quaternions, using doubled integer coordinates. It checks 15 unordered overlaps per triple, the three sign actions, the sampled lower bound and the example of three zero traces. The minimum among these samples need not equal the universal lower bound. Rational checks exercise the growth estimates and bound on the shell series. The timing diagnostic uses floating-point arithmetic and has no role in the proof. The browser runs check the controls separately. None is a simulation of a tuned Wilson field.

## Source and overlap check

Self-review on 29 December 2026. The review compared the exact primary version and local release code with the required assessment. The web copies are cited by version or DOI. The compiler and Lean input digests are in the inventory. Searches were scoped to the winding obstruction, frame inequality, and stationary movement method. No claim of global novelty or independent review is made.

- **Verified input.** A. Shabir, B. E. Gunara and M. Faizal, [Spectral Convergence and Continuum Gap Persistence in Yang-Mills Theory, v1](https://arxiv.org/pdf/2612.30552v1#page=503), Appendix U, (U.174)–(U.180). The paper's untuned obstruction is prior work. Its side count is our N. Compare its area test with [the new proof](WINDING.md). Release modules Winding146, WindingUniform, WilsonPressureBound, PressureYMTest, GroundSpectrum, CenterWordWindows and their imports supply the finite geometry, pressure and transfer results. The six-route selection, cost consequence and new scale comparison are in this client. The paper's [positive-time matching discussion](https://arxiv.org/pdf/2612.30552v1#page=526) is distinct from the winding example.
- **Known after translation.** The frame inequality is the classical Welch bound. See [Three proofs of the Benedetto–Fickus theorem, v1, Proposition 1](https://arxiv.org/pdf/2112.02916v1#page=2). Our vectors are real of dimension four and the frame size is six. We give a self-contained Lean proof.
- **Adjacent method.** A. Eberle and F. Lörler, [Non-reversible lifts of reversible diffusion processes and relaxation times](https://doi.org/10.1007/s00440-024-01308-x), [Example 3, Hamiltonian dynamics](https://d-nb.info/134626337X/34#page=8). Stationarity and integration over Gaussian velocities give the directional gradient identity in Euclidean space. The compact cotangent calculation is given separately in the guide. This source supplies no proposed Wilson mixing estimate.

**Verdict on the requested tuned estimate — conditional on a common motion bound and the specified analytic and matching inputs.** The larger assertion covering all refinements and all centered signals is refuted. There is no inference in either direction from the upper bound on the full spectral edge to a separate positive gap on matched local states.
