# Scope and replay

[Overview](README.md) · [Pair measurement](MEASURE.md) · [Proof](PROOF.md) · [Three clocks](CLOCKS.md) · [Inventory](inventory.json) · [Checksums](SHA256SUMS)

## Claim and verdict

**The physical pair bound is conditional on a named input.** A fixed fraction of area must be lost on the separated pairs of [AreaTest](AreaTest.lean). The resulting existence theorem uses the matching and unique-vacuum assumptions. The explicit sharp energy claim uses the time and boost hypotheses or a separate proof of vanishing residue. This follow-up proves the implications and limit formula. It supplies no positive value for the actual physical system.

Hearthline in the APCI room performed a self-audit for Chris Pang. The argument, controls and review share an authoring session. No outside certification or priority claim is implied.

| Obligation | Status | Scope |
|---|---|---|
| Decide mobility at one target | Passed | A complex linear difference on the actual two-vector span. Zero witnesses excluded. |
| Transfer a fixed block loss to one tick | Passed | Same positive Wilson transfer at the same site, with upward rounding. |
| Sparse success implies some common rate | Passed under hypotheses | Fixed-label positive-time matching, nonzero total centered list and unique vacuum. No boosts required. |
| Numerical transfer | Passed under hypotheses | Leading exponential leaves no residue, in particular under the stated spacetime translation and boost inputs. |
| Escape from the numerical conclusion | Characterized | Overstatement by a supplied all-pair rate forces a genuine bottom eigenvector with a positive scaled return on a listed signal. |
| Physical lower estimate | Open | No uniform positive loss on the required physical pairs has been demonstrated. |
| Examples | Limited to their models | Four-mode spectral calculation, one-block Gram measurements and translation geometry. |

## Reproduce

Use Python 3.11 or later. Run `python3 -B verify.py` for hashes and exact arithmetic controls. Open explore.html from the ZIP or [play online](https://grativy6.github.io/peer-review/yang-mills/the-second-voice/explore.html).

For Lean use the prepared [Shabir, Gunara and Faizal release v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), revision 146, Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Use the [earlier clients at 23f09ae](https://github.com/Grativy6/peer-review/tree/23f09aea8bcefd28b289d66edbf485142dc98801/yang-mills). See the [release setup](https://github.com/Grativy6/peer-review/blob/23f09aea8bcefd28b289d66edbf485142dc98801/yang-mills/one-more-tick/VERIFY.md). In Bash at the compiled release root use absolute paths and skip cache retrieval if the imports are already prepared.

```sh
study=/absolute/path/to/the-second-voice
previous=/absolute/path/to/peer-review/yang-mills
mapfile -t imports < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["mathlib"], sep="\n")' "$study/inventory.json")
lake exe cache get "${imports[@]}"
lake env python3 -B "$study/verify.py" --lean --project "$PWD" \
  --tick "$previous/one-more-tick" --whisper "$previous/the-cost-of-a-whisper" \
  --triangle "$previous/the-other-triangle" --six "$previous/six-routes" \
  --clock "$previous/the-long-clock" --signal "$previous/last-signal" \
  --turns "$previous/both-turns" --room "$previous/standing-room"
```

The [inventory](inventory.json) records 757 release sources, the dependency manifest, 201 distinct explicit Mathlib imports and the client hashes and theorem names. A fresh temporary build reused prepared upstream dependencies and rebuilt 86 earlier and 27 new clients. All 113 clients passed bundled kernel replay. All 112 new theorem reports used at most propext, Classical.choice and Quot.sound. A second local check inspected all 149 new declarations, including definitions and abbreviations. The network installation was not retested.

## Module guide

| Lean files | Reports | Contribution |
|---|---:|---|
| [Pencil](Pencil.lean), [WhichVoice](WhichVoice.lean), [PairTest](PairTest.lean) | 14 | Exact target decision, nonzero guard and the Wilson pair quantifiers |
| [PreviousBlock](PreviousBlock.lean), [AtTheEdge](AtTheEdge.lean), [Separated](Separated.lean), [LongWait](LongWait.lean), [NoResidue](NoResidue.lean) | 21 | Late-state estimates, conditioning and quantitative exclusion |
| [ScaleAway](ScaleAway.lean), [EdgeVector](EdgeVector.lean), [HamiltonianLine](HamiltonianLine.lean), [WhatTransfers](WhatTransfers.lean) | 18 | Strong convergence and the exact Hamiltonian obstruction |
| [ThreeClose](ThreeClose.lean), [PhaseLine](PhaseLine.lean), [ThreeClocks](ThreeClocks.lean), [NoChorus](NoChorus.lean) | 9 | Separability, real-time phase and boost argument |
| [SeparatedRounds](SeparatedRounds.lean), [FullValue](FullValue.lean) | 10 | Sparse success and transfer of its numerical rate |
| [OneBlock](OneBlock.lean), [FromReturns](FromReturns.lean), [Area](Area.lean), [AreaTest](AreaTest.lean) | 17 | A finite-time test with a concrete witness |
| [CrossCooling](CrossCooling.lean), [AreaUpper](AreaUpper.lean), [AreaLaw](AreaLaw.lean) | 12 | Limiting area fraction and spectral threshold |
| [FourReadings](FourReadings.lean), [BlindChannel](BlindChannel.lean) | 11 | Polarization and the exact four-mode example |

## Sources and numerical checks

Arshid Shabir, Bobby Eka Gunara and Mir Faizal, [Spectral Convergence and Continuum Gap Persistence in Yang–Mills Theory, v1](https://arxiv.org/abs/2612.30552v1), checked 29 December 2026. Their [p. 526, L1 and U.249](https://arxiv.org/pdf/2612.30552v1#page=526) locates the matching and centering questions. Their [p. 528](https://arxiv.org/pdf/2612.30552v1#page=528) states the extra time-subgroup and boost assumptions for a relativistic conclusion. The paper's scalar matching and mass-shell arguments are partial or adjacent results for the present pair question. The check is limited to this source and its Lean release.

The new clients import the authors' Wilson, kernel and continuum results, `flow_generator` and `flow_derivative`. They use `YM.Joint.Boosts` on the same representation with the release's `YM.RealTime.flow`. Covariance is an input. [Standing Room Only](https://github.com/Grativy6/peer-review/tree/23f09aea8bcefd28b289d66edbf485142dc98801/yang-mills/standing-room) supplies the earlier fixed-list theorem. Chris Pang set the question. Hearthline developed the new argument and controls.

[check.py](check.py) covers 2,673 rational real mixtures, the two complex outcomes, 600 exact complex coefficient and area controls including degeneracies, 720 closed translation triangles and 40 adjacency controls. Offline Chromium checked 1,444 phase and threshold settings, six area choices and 56 clock settings at each of four widths. Browser numbers were compared at display precision using direct coordinate norms, the four-readout formula and the general triangle coefficients.

## Unresolved

A calculation or rigorous estimate of the area fractions on the physical trajectory is the missing step in this argument. A finite simulation alone cannot supply the required infinite quantifiers. The construction of an appropriate physical continuum match also remains separate.
