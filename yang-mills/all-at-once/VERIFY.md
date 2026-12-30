# What the checkmarks cover

[Overview](README.md) · [Spatial calculation](PROOF.md) · [Area estimate](AREA.md) · [Inventory](inventory.json) · [Hashes](SHA256SUMS)

## Claim and verdict

**The uniform physical area-loss claim is conditional on a named input.** For instance [OftenEnd](LatePair.lean#L43) asks for a fixed positive lower bound on the normalized spatial response divided by the mesh, with the specified nested late-pair quantifiers. We did not prove that input. The finite-cutoff inequalities and the fixed-first-round results below have different scopes.

Chris Pang requested the Yang–Mills area estimate. Hearthline in the APCI room produced these Lean clients and this self-review. They share an authoring session. There has been no outside review of this packet.

| Question | Evidence | Remaining boundary |
|---|---|---|
| Is the central slice governed by the claimed density? | [Marginals](ThreeSlices.lean) and [prediction error](PairPrediction.lean) pass in Lean for the stated positive kernel and vacuum data. | The spatial responses use the actual vacuum probability. |
| Can the readings be added? | [One sparse set](SpatialSum.lean#L52) and [four-color cover](WholeSlice.lean#L75) pass on the physical Wilson step. | Turns are bounded. Each continuous real mask must be bounded by one and invariant under the other turns of its color. |
| Is the area bound quantitative? | [physical_area](LastSlice.lean#L76) gives an explicit upper bound on squared area given the spatial statistic. | A fraction requires positive starting area. |
| Can the statistic actually be positive? | [finite_test](StrictLoss.lean#L36) gives a witness on every even cutoff for each nonflat pair. | The witness and its value can depend on the site and both rounds. |
| Does any loss survive the lattice limits? | [finite_first](AnyPartner.lean#L62) passes under the continuum matching and unique-vacuum hypotheses. | The first-round ceiling is fixed before choosing the constant. |
| Does one constant work as both ages grow? | [common_from_grid](LatePair.lean#L83) and [physical_threshold](LatePair.lean#L111) verify the conditional implications. | The spatial lower estimate is open. The quantitative pair conclusion uses additional time and boost data. |

The quickest review is to inspect the hypotheses in the first line of [spatial_sum](SpatialSum.lean#L52), the endpoint requirement in [EndTest](LatePair.lean#L36), and the quantifier order immediately below it. A proof checker can faithfully verify a conditional statement whose physical premise has yet to be demonstrated.

## Reproduction

Use Python 3.11 or later. Run `python3 -B verify.py` for checksums and rational controls. Open explore.html from the ZIP or [play online](https://grativy6.github.io/peer-review/yang-mills/all-at-once/explore.html).

For Lean use the compiled [Shabir, Gunara and Faizal release v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), revision 146, Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and [the earlier clients at 20bb5a0](https://github.com/Grativy6/peer-review/tree/20bb5a0ba3303940e4a00c25e4ae704761177000/yang-mills). See [release setup](https://github.com/Grativy6/peer-review/blob/20bb5a0ba3303940e4a00c25e4ae704761177000/yang-mills/one-more-tick/VERIFY.md). From the compiled project root in Bash, set absolute paths. Skip the cache command if the imports are already present.

```sh
study=/absolute/path/to/all-at-once
previous=/absolute/path/to/peer-review/yang-mills
mapfile -t imports < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["mathlib"], sep="\n")' "$study/inventory.json")
lake exe cache get "${imports[@]}"
lake env python3 -B "$study/verify.py" --lean --project "$PWD" \
  --tick "$previous/one-more-tick" --whisper "$previous/the-cost-of-a-whisper" \
  --triangle "$previous/the-other-triangle" --six "$previous/six-routes" \
  --clock "$previous/the-long-clock" --signal "$previous/last-signal" \
  --turns "$previous/both-turns" --room "$previous/standing-room" \
  --voice "$previous/the-second-voice"
```

The inventory checks the manifest and pins 757 release sources, 201 distinct explicit Mathlib imports, client hashes and expected theorem names. A fresh temporary client build reused the prepared release objects and Mathlib. All 111 earlier clients and 23 new modules passed bundled kernel replay. The 101 new theorem reports used at most propext, Classical.choice and Quot.sound. A second local audit checked 146 names including definitions, structures and abbreviations. No clean network installation was attempted.

## Module guide

| Sources | Reports | Scope |
|---|---:|---|
| [SumOfSquares](SumOfSquares.lean), [Reweight](Reweight.lean), [Parallel](Parallel.lean) | 12 | Bessel bound and change of variables |
| [ThreeSlices](ThreeSlices.lean), [PairPrediction](PairPrediction.lean), [SpatialBank](SpatialBank.lean) | 12 | Actual density, vacuum and residual |
| [NoSharedSquare](NoSharedSquare.lean), [ColumnTurn](ColumnTurn.lean), [SpatialSum](SpatialSum.lean) | 11 | Mixed difference, two wings, spatial response |
| [FourColors](FourColors.lean), [WholeSlice](WholeSlice.lean) | 9 | Periodic coloring and full sum |
| [AreaStep](AreaStep.lean), [TickReceipt](TickReceipt.lean), [BlockBill](BlockBill.lean) | 17 | Changing directions and accumulation over time |
| [LastSlice](LastSlice.lean), [LatePair](LatePair.lean) | 9 | One endpoint and the pair criterion |
| [AnyPartner](AnyPartner.lean), [ManyLinks](ManyLinks.lean), [SingleList](SingleList.lean) | 10 | Uniformity, individual winners, failure consequences |
| [PositiveMask](PositiveMask.lean), [LiveGrid](LiveGrid.lean), [StrictLoss](StrictLoss.lean) | 9 | Existence of a positive spatial test |
| [ManySwitches](ManySwitches.lean) | 12 | Independent signs and forbidden parity weights |

## Sources, translation and controls

Arshid Shabir, Bobby Eka Gunara and Mir Faizal, [Spectral Convergence and Continuum Gap Persistence in Yang–Mills Theory, v1](https://arxiv.org/abs/2612.30552v1), checked 29 December 2026. See [p. 525, U.244–245](https://arxiv.org/pdf/2612.30552v1#page=525) for the stationary normalization and index order, and [p. 526, U.249](https://arxiv.org/pdf/2612.30552v1#page=526) for the centered family. Their release supplies the transfer and vacuum, the sparse-column definition and the positive-time machinery. In particular `WilsonSparseTorus.lean` already identifies the sparse geometry and a kernel factorization. `WilsonColumnBridge.lean` treats conditional column spreads. These are partial or adjacent results for the masked spatial statistic proved here. This check concerns the pinned source, with no claim of priority.

The paper subtracts a field-independent spatial constant in the quoted passage. Here the prior client family sets the reduction flag to false. A constant shift multiplies the entire unnormalized kernel and its top eigenvalue by the same positive scalar, which cancels from the normalized transfer and from each wing density. That convention comparison is a hand check. The Lean proof fixes a single convention throughout.

Earlier work by Chris Pang with Hearthline supplies the [turn price](https://github.com/Grativy6/peer-review/tree/20bb5a0ba3303940e4a00c25e4ae704761177000/yang-mills/both-turns), [winner selection](https://github.com/Grativy6/peer-review/tree/20bb5a0ba3303940e4a00c25e4ae704761177000/yang-mills/standing-room) and [area transfer](https://github.com/Grativy6/peer-review/tree/20bb5a0ba3303940e4a00c25e4ae704761177000/yang-mills/the-second-voice).

[check.py](check.py) checks 22,872 squares across seven even tori and an odd-side failure, 32 noncommuting rational SU(2) three-slice comparisons, 64 finite conditional laws, 10 sign models and 180 rational block comparisons. The browser was checked offline at four viewport widths with 1,155 geometry states, 288 switch settings and 51 hypothetical area schedules at each width. The arithmetic checks supplement the Lean proofs. No measured Yang–Mills ensemble entered the controls.

## Unresolved

The total spatial response divided by $a\|u\|^2$ has no proven positive lower bound uniform over arbitrarily late first rounds here. Computing that ratio on a finite grid would be a useful diagnostic. A finite grid cannot establish the full quantifiers.
