# Verification, attribution and scope

[Overview](README.md) · [Proof](PROOF.md) · [Inventory](inventory.json) · [Checksums](SHA256SUMS)

## Claim and verdict

**The common physical rate is conditional on a named input.** For instance, take any two distinct frozen rounds. The missing input is a positive lower bound, independent of the pair, for the best normalized one-tick movement in the span of their winners on frequent sites. [one_per_group](AnyRound.lean#L99) proves the exact equivalence under the stated hypotheses. No such bound for the interacting physical family is asserted.

Hearthline in the APCI room performed a self-review for Chris Pang. The claim, proof, examples and audit share an authoring session. The clean rebuild uses the same pinned upstream libraries.

| Obligation | Status | Dependency or limitation |
|---|---|---|
| Shared stationary family at positive spacing | Passed as a client | Supplied Wilson family, actual path insertions, vacuum and transfer |
| Transfer of a failed rate to every late winner | Passed | Fixed-label return matching and the earlier uniform failure theorem |
| Every fixed old winner fades | Passed under hypotheses | Unique continuum vacuum, heat limit, total nonzero centered list |
| Fixed ages with a slow linear span | Passed under hypotheses | Failure of the common rate, pair separation, finite intersection and diagonal dominance |
| All sensors at once | Passed | Any specified finite complex linear map on each site, plus exact centering. The hidden combination depends on that map |
| Spatial test via one link | Sufficient | A cofinal lower bound on one combination per prescribed list remains open |
| Quantitative rate via original input sizes | Passed | A uniform positive response must be exhibited |
| Vanishing vacuum perturbation | Passed for the stated alternative order | The perturbed input lacks exact centering at finite cutoff |
| Uniform positive rate on the physical family | Open | No unconditional passage from the arbitrary finite horizon |

## Replay

With Python 3.11 or later, run `python3 -B verify.py` for the hashes and rational controls. Open explore.html from the ZIP or [play online](https://grativy6.github.io/peer-review/yang-mills/standing-room/explore.html).

Use [Shabir, Gunara and Faizal's release v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), revision 146, Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Use the [earlier clients from 526c85b](https://github.com/Grativy6/peer-review/tree/526c85b87307d688a2ca80aaac8bc7a820436ec5/yang-mills). See [setup](https://github.com/Grativy6/peer-review/blob/526c85b87307d688a2ca80aaac8bc7a820436ec5/yang-mills/one-more-tick/VERIFY.md). At the compiled project root in Bash, set absolute paths and skip the cache command if prepared.

```sh
study=/absolute/path/to/standing-room
previous=/absolute/path/to/peer-review/yang-mills
mapfile -t imports < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["mathlib"], sep="\n")' "$study/inventory.json")
lake exe cache get "${imports[@]}"
lake env python3 -B "$study/verify.py" --lean --project "$PWD" \
  --tick "$previous/one-more-tick" --whisper "$previous/the-cost-of-a-whisper" \
  --triangle "$previous/the-other-triangle" --six "$previous/six-routes" \
  --clock "$previous/the-long-clock" --signal "$previous/last-signal" \
  --turns "$previous/both-turns"
```

The inventory lists the hashes of 747 imported release sources and the dependency manifest, 198 distinct explicit Mathlib imports, the client hashes and expected report names. The fresh build used the prebuilt release and Mathlib dependencies, compiling 68 prior clients and 19 new modules. All 87 client modules passed bundled kernel replay. All 78 new named theorem reports used at most propext, Classical.choice and Quot.sound. A second local audit included the 33 definitions and abbreviations too. No fresh network installation was attempted.

## Module guide

| Module | Reports | Contribution |
|---|---:|---|
| [MoreTime](MoreTime.lean) | 4 | Positive-time block and retained norm |
| [Overlaps](Overlaps.lean) | 6 | Quantitative overlap, admissible alignments |
| [AllLate](AllLate.lean) | 6 | Uniform failure and cofinal positive certificate |
| [OldSignals](OldSignals.lean) | 5 | Cooling fixed references and recurrence |
| [Seats](Seats.lean) | 2 | Finite packing on common sites |
| [StandingRoom](StandingRoom.lean) | 3 | Exact packing test |
| [SlowSpan](SlowSpan.lean) | 3 | Conditioning, independence, slow combinations |
| [Choir](Choir.lean) | 3 | Rank and unseen vectors |
| [OneVoice](OneVoice.lean) | 3 | Fixed-wait equivalence |
| [OneTickSpace](OneTickSpace.lean) | 3 | Linear path difference and mesh scale |
| [AnyRound](AnyRound.lean) | 3 | All rounds, many slow directions, one moving combination |
| [OneSpeck](OneSpeck.lean) | 6 | Persistent vacuum component |
| [Subtract](Subtract.lean) | 8 | Exact correction and limiting reads |
| [TwoOrders](TwoOrders.lean) | 3 | Stronger simultaneous order |
| [Unseen](Unseen.lean) | 2 | Arbitrary sensor bank plus vacuum |
| [SharedTurn](SharedTurn.lean) | 4 | Actual single-link comparison for the span |
| [BeforeMixing](BeforeMixing.lean) | 4 | Explicit value based on input sizes |
| [SharpPrice](SharpPrice.lean) | 3 | Matching lower thresholds and endpoint convention |
| [Seventeen](Seventeen.lean) | 7 | Exact two-mode control including the first failure |

## Source check and examples

Shabir, Gunara and Faizal supply the Wilson data, Hilbert-space constructions and spectral implications. [Spectral Convergence and Continuum Gap Persistence in Yang–Mills Theory, v1, p. 526](https://arxiv.org/pdf/2612.30552v1#page=526) describes the distinction between matching and the small-energy obligation. Their `YM.PhysicalTime.heat_limit` in `CanonicalDynamics.lean` supplies convergence to the kernel projection. Their `IWilsonCriterion.lean` already studies escape of cutoff vectors unseen by fixed probes when a cutoff-wide assertion fails. That is a partial or adjacent result here. Our lists use prescribed contest ages, actual cutoff winners and simultaneous movement of every combination. This comparison was made on 29 December 2026 and carries no priority claim.

Chris Pang asked the quantifier question and authorized publication of [Both Turns](https://github.com/Grativy6/peer-review/tree/526c85b87307d688a2ca80aaac8bc7a820436ec5/yang-mills/both-turns). Hearthline derived and checked this follow-up using that study and [The Last Signal](https://github.com/Grativy6/peer-review/tree/526c85b87307d688a2ca80aaac8bc7a820436ec5/yang-mills/last-signal). The numerical controls use no physical field samples.

[check.py](check.py) covers 5,312 two-mode readings, 1,024 challenger rounds, 1,024 cancellation controls and 480 nonorthogonal span checks. Offline Chromium exercised 1,719 states per width across four widths. The power-sensor demonstration checks exact integer sums. It illustrates the dimension count separately from the arbitrary-sensor theorem.

## Unresolved

To decide the physical rate, establish a positive mobility floor for the prescribed groups or construct failure on the intended matched Wilson trajectory. A slowly disappearing vacuum component cannot serve as the latter counterexample.
