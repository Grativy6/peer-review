# Verification and scope

[Overview](README.md) · [Spatial argument](PROOF.md) · [Limits](WINDOW.md) · [Inventory](inventory.json) · [Checksums](SHA256SUMS)

## Claim and verdict

**The whole-family positive rate is conditional on a named input.** The exact remaining condition is $\inf_N m_N>0$ for the roster in [FiniteWindow](FiniteWindow.lean). The more concrete single-link response in [WinningRate](WinningRate.lean) suffices. Its cofinal lower bound remains unproved.

This is Hearthline's self-review for Chris Pang. The build and kernel checks are local. The mathematical argument, audit and examples share an authoring session.

| Obligation | Status | Evidence and boundary |
|---|---|---|
| Opposite orientations, spatial cost and vacuum | Passed | Noncommuting products, actual periodic geometry, positive kernel, ground eigen-equation and both marginals |
| Physical winner, all cutoffs | Passed | Physical sector restriction, positive number of heat ticks and continuous vacuum quotient on the supplied Wilson family |
| Strict positivity for some single-link turn | Passed | Input nonzero and orthogonal to the lattice vacuum, a link and turn can depend on the winner |
| One positive rate through any fixed horizon | Passed under hypotheses | Continuum heat model, total nonzero centered list, unique vacuum and positive-time return matching |
| Rate independent of the horizon | Conditional | [Exact condition](FiniteWindow.lean#L114) and [sufficient response](WinningRate.lean#L107) |
| Attainment of the raw kernel cost | Hand calculation and finite controls | No equality claim for the integrated comparison |
| Construction of the physical continuum match or a solution for every gauge group | Outside the proved scope | The lattice application uses the specified stationary SU(2) family |

## Reproduce

From the unpacked directory run `python3 -B verify.py` with Python 3.11 or later for hashes and rational controls. Open explore.html from the ZIP or [play online](https://grativy6.github.io/peer-review/yang-mills/both-turns/explore.html).

For Lean use the compiled [Shabir, Gunara and Faizal release v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), revision 146, Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and the [review 21 sources at e317ea4](https://github.com/Grativy6/peer-review/tree/e317ea4b8161c55aea8c15a4d8cf4e90bf568e3a/yang-mills). See the [release setup](https://github.com/Grativy6/peer-review/blob/e317ea4b8161c55aea8c15a4d8cf4e90bf568e3a/yang-mills/one-more-tick/VERIFY.md). At the compiled release root in Bash, use absolute paths. Skip cache retrieval if the imports are already present.

```sh
study=/absolute/path/to/both-turns
previous=/absolute/path/to/peer-review/yang-mills
mapfile -t imports < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["mathlib"], sep="\n")' "$study/inventory.json")
lake exe cache get "${imports[@]}"
lake env python3 -B "$study/verify.py" --lean --project "$PWD" \
  --tick "$previous/one-more-tick" --whisper "$previous/the-cost-of-a-whisper" \
  --triangle "$previous/the-other-triangle" --six "$previous/six-routes" \
  --clock "$previous/the-long-clock" --signal "$previous/last-signal"
```

The inventory checks 747 release source hashes, the dependency manifest, 198 explicit Mathlib imports in the scanned closure and the client sources. A fresh temporary build reused the prepared upstream objects. It compiled 50 previous and 18 new client modules. All 68 passed bundled kernel replay. All 88 new theorem reports used only subsets of propext, Classical.choice and Quot.sound. The verifier checks expected names and rejects warnings and placeholders. A fresh network installation was not tested.

## The 18 new modules

| Source | Reports | Role |
|---|---:|---|
| [Opposite](Opposite.lean) | 6 | Inverses and products of turns |
| [FourCorners](FourCorners.lean) | 3 | Normalized traces, full spatial potential and temporal score |
| [TurningCost](TurningCost.lean) | 4 | Four incidences per edge and the kernel inequality |
| [VacuumBend](VacuumBend.lean) | 8 | Vacuum, density and integral inequalities |
| [RowPrice](RowPrice.lean) | 6 | Conditional error controlled in two orientations |
| [SpatialReply](SpatialReply.lean) | 6 | Weighted spatial statistic and absolute response |
| [CrossReading](CrossReading.lean) | 5 | Exact normalized pairing |
| [JointMotion](JointMotion.lean) | 2 | From the stationary pair to the temporal jump |
| [WilsonReply](WilsonReply.lean) | 3 | Physical slab and continuous realization |
| [ChosenTurn](ChosenTurn.lean) | 5 | Heat-prepared local winner and collective price |
| [SmallLink](SmallLink.lean) | 3 | A small single-link witness in a connected group |
| [LiveWinner](LiveWinner.lean) | 4 | Strict finite rate on every live centered input |
| [Roster](Roster.lean) | 9 | Finite thresholds and exact limiting value |
| [FiniteWindow](FiniteWindow.lean) | 6 | All rounds through a fixed horizon, uniformity criterion |
| [OneEdge](OneEdge.lean) | 4 | Exact one-edge incidence on side at least two |
| [SpatialTest](SpatialTest.lean) | 4 | Collective response sufficient for a gap and failure implication |
| [NaturalRadius](NaturalRadius.lean) | 4 | Single-link exponent and radius |
| [WinningRate](WinningRate.lean) | 6 | Positive motion in physical units and full-family implication |

## Controls and attribution

[check.py](check.py) evaluates quaternion products with rational coordinates. For each side 2, 3 and 4 it checks ten sampled backgrounds, a simultaneous translation on half the edges, a single-edge translation and an equality with both slices flat. It also checks 1,000 weighted scalar comparisons and 50 horizon controls. Offline Chromium compared both displayed log changes, the combined cost, turn size and bound against direct evaluations on 10,731 settings at each of four viewport widths. The numerical comparisons use absolute tolerance 0.0000050001. The display is a kernel calculation.

Credit to Shabir, Gunara and Faizal for the Wilson definitions, fixed subspace, kernel, vacuum, connectedness, link witnesses and continuum implications. Their [one-link comparison, U.164](https://arxiv.org/pdf/2612.30552v1#page=499) and [discussion of countable matching, U.249](https://arxiv.org/pdf/2612.30552v1#page=526) locate the two source questions. The earlier [Wilson speed limit](https://github.com/Grativy6/peer-review/tree/e317ea4b8161c55aea8c15a4d8cf4e90bf568e3a/yang-mills/the-long-clock) and [contests](https://github.com/Grativy6/peer-review/tree/e317ea4b8161c55aea8c15a4d8cf4e90bf568e3a/yang-mills/last-signal) are work by Chris Pang with Hearthline. Chris requested the winning-signal estimate. Hearthline developed and checked this follow-up.

## Unresolved

The independent numerical controls exercise formulas on specified inputs. Establishing the size of the selected response on the cofinal physical family is the next research obligation.
