# Replay, references and proof boundary

[Overview](README.md) · [Argument](LINK.md) · [Map](MAP.md)

## Reproduction

Run `python3 -B verify.py` in the unpacked study with Python 3.11 or later for file digests and the exact finite controls. In the download, open `explore.html` locally. Or play [the faint signal](https://grativy6.github.io/peer-review/yang-mills/the-quiet-grid/explore.html). The plot uses ordinary floating-point arithmetic to illustrate the analytic formulas.

The proof client uses Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, the compiled [revision 146 development](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), and [One More Tick at commit 7bc5662](https://github.com/Grativy6/peer-review/tree/7bc5662040c8f9f1870d7ebc87e056dcfa4041c1/yang-mills/one-more-tick). The previous client's [replay instructions](https://github.com/Grativy6/peer-review/blob/7bc5662040c8f9f1870d7ebc87e056dcfa4041c1/yang-mills/one-more-tick/VERIFY.md) identify the upstream project. Use an existing verified build with all upstream dependencies. From its project root in Bash, set the two absolute paths and run

```sh
blocks=/absolute/path/to/wilson-blocks
tick=/absolute/path/to/one-more-tick
mapfile -t imports < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["mathlib"], sep="\n")' "$blocks/inventory.json")
lake exe cache get "${imports[@]}"
lake env python3 -B "$blocks/verify.py" --lean --project "$PWD" --tick "$tick"
```

The cache step needs network access only for missing dependencies. The replay itself is offline. The script checks 398 upstream source digests and uses the corresponding existing compiled dependencies. The eight imported One More Tick modules and the eleven new modules are rebuilt in a fresh directory. The final count is for new declarations only. The checker verifies the axiom reports against subsets of propext, Classical.choice and Quot.sound and asks Lean's bundled checker to replay each client.

## Recorded replay

A fresh unpacking was checked against the pinned release build and the verified public One More Tick sources. All eleven new modules and all eight imported clients passed kernel replay. The eleven new modules report 46 named results. These are partial checks of the written mathematical argument.

## What is checked

| File | Reports | Content |
|---|---:|---|
| [HaarStep](HaarStep.lean) | 6 | Scalar overlap inequality, conditional variance cost, translated chain and Haar averaging |
| [OrbitMix](OrbitMix.lean) | 2 | Exponential norm loss from the price and the Hilbert orbit contraction under stated hypotheses |
| [WilsonStep](WilsonStep.lean) | 3 | Quaternion identity and logarithmic budget given the staple and angular-root inputs |
| [LongPaths](LongPaths.lean) | 3 | Endpoint pairing from intermediate contractions and a concrete large scalar example |
| [CoarseCuts](CoarseCuts.lean) | 6 | Joint measure domination implies all-set and all-direction bounds using the paper's CheegerCuts definitions |
| [Price](Price.lean) | 5 | The coarser linear-in-J price and explicit conductance and variance estimates |
| [JointMix](JointMix.lean) | 5 | Reciprocal-density bounds and the integrated joint correlation estimate |
| [SignalBounds](SignalBounds.lean) | 3 | Nonlinear product measurement under conditional independence, square-root threshold and rare-set arithmetic |
| [Strip](Strip.lean) | 4 | Removing a genuinely fast column from a finite probe bank |
| [ResidualRate](ResidualRate.lean) | 4 | Applying that removal to the prior test, compression and low-window bounds |
| [Faint](Faint.lean) | 5 | Slow hidden energy, small-column arithmetic, persistent tail, cyclic recovery and separation |

**The complete lattice result has a written proof and partial formalization.** In particular the Wilson Gibbs disintegration, group-root construction, path geometry in all sizes, identification of the translation orbit with the convolution operators, the endpoint density representation, passage to arbitrary measurable signals and the physical single-slice lift are hand arguments. The Lean files expose the corresponding hypotheses. The stronger square-root estimate and the simpler product domination are distinct routes. The definition-level CheegerCuts client uses the simpler route. The rare-event comparison for the sharper route is in SignalBounds. No test here proves the full remaining rate or all-volume matching.

## Independent finite controls

- Enumerate 54,813 spatial plaquettes on seven tori. No elementary face contains two selected private links. Marking every link instead creates a conflict on every test lattice.
- Check the product reciprocal identity and a collection of 360 signed sums with exact fractions at three biases.
- Test stationarity, reversibility, the first 16 correlations and a conservative late failure of rate one at seven spacings. The displayed integer crossing uses the actual exponential. The control program uses a strict rational upper bound.
- Compute exact binomial tails for four majority examples with up to 6,561 reports.

## Sources

Shabir, Gunara and Faizal, [equation (8.1), p. 37 of the PDF](https://arxiv.org/pdf/2612.30552v1#page=37), the [temporal gauge and Wilson transfer construction](https://arxiv.org/pdf/2612.30552v1#page=79), [Example G.7](https://arxiv.org/pdf/2612.30552v1#page=170) and the distinction between one-time compression and full transfer in Hypothesis 4.2. We specialize the explicit path system and the original fine Wilson law. We do not claim that the given tuning and reconstruction assumptions force this choice or the required volume relation.

The geometric selection of independent links builds on the independent-edge method in [Chatterjee, Lemma 12.3](https://arxiv.org/pdf/2006.16229#page=32). The [compact-group exponential argument](https://metaphor.ethz.ch/x/2020/hs/401-3225-00L/notes/lieGroupsI_notes.pdf#page=41) supplies context for the optional general-group extension. The primary SU(2) calculation uses its explicit quaternion roots. Related work was checked for context, without a global novelty claim.

