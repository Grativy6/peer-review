# Verification and sources

[Overview](README.md) · [Map](MAP.md) · [File hashes](SHA256SUMS) · [Import and declaration inventory](inventory.json)

## Reproduce

Use Python 3.11 or later. Run `python3 -B verify.py` for hashes and exact rational controls. Open explore.html from the ZIP or [play online](https://grativy6.github.io/peer-review/yang-mills/last-signal/explore.html).

For Lean use the prepared [Shabir, Gunara and Faizal release v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), revision 146, Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Use the [earlier clients from f76baf9](https://github.com/Grativy6/peer-review/tree/f76baf945681d86e7b361f80c0498ae67fd74d3e/yang-mills). See the [release setup](https://github.com/Grativy6/peer-review/blob/f76baf945681d86e7b361f80c0498ae67fd74d3e/yang-mills/one-more-tick/VERIFY.md). At the compiled project root in Bash, set absolute paths. Skip the cache command when dependencies are present.

```sh
study=/absolute/path/to/last-signal
previous=/absolute/path/to/peer-review/yang-mills
mapfile -t imports < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["mathlib"], sep="\n")' "$study/inventory.json")
lake exe cache get "${imports[@]}"
lake env python3 -B "$study/verify.py" --lean --project "$PWD" \
  --tick "$previous/one-more-tick" --whisper "$previous/the-cost-of-a-whisper" \
  --triangle "$previous/the-other-triangle" --six "$previous/six-routes" \
  --clock "$previous/the-long-clock"
```

## Checked locally

The inventory pins the manifest and 747 release sources in the import closure, with 198 distinct explicit Mathlib imports. A temporary build used the prepared upstream objects and freshly compiled 37 previous clients and these 14 modules. All 51 client modules passed bundled kernel replay. All 81 new named reports used at most propext, Classical.choice and Quot.sound. The verifier checks the Lean compiler hash, module hashes, expected names and dependencies, rejects compiler warnings and runs `leanchecker`. The current replay reused previously prepared release and Mathlib dependencies. A clean network install has not been tested.

| Module | Reports | Check |
|---|---:|---|
| [Persistence](Persistence.lean) | 6 | Growth from one violation and geometric error scales |
| [TwoAtATime](TwoAtATime.lean) | 5 | Fair schedule, exact, interval and additive decisions |
| [NoEscape](NoEscape.lean) | 4 | Persistence and the arbitrarily late pass test |
| [MovingTarget](MovingTarget.lean) | 2 | One threshold round across different cutoffs |
| [Cooling](Cooling.lean) | 9 | Positive-time normalization and individual sharp decay |
| [WholeFamily](WholeFamily.lean) | 3 | Spectral equivalence on a total family |
| [SharpReading](SharpReading.lean) | 8 | Limiting retention and positive separation |
| [OneStep](OneStep.lean) | 5 | Backward and forward windows, mesh rounding |
| [Neighbor](Neighbor.lean) | 6 | Stationary Wilson pair, fixed-label transfer |
| [WilsonFamily](WilsonFamily.lean) | 7 | Limiting choice and nested tests |
| [CutoffContest](CutoffContest.lean) | 4 | Finite-site choices and admissible winners |
| [AcrossCutoffs](AcrossCutoffs.lean) | 6 | Cofinal criterion and uniform failure |
| [PriceOfMotion](PriceOfMotion.lean) | 4 | Cost comparison, sufficient motion, whole-family bound |
| [SameOpening](SameOpening.lean) | 12 | Same first pair, arbitrary finite agreement, two different sharp limits |

## Credits and scope

Shabir, Gunara and Faizal supply the physical definitions, stationary Wilson structure, sampled norm recovery, closed-span extension and spectral conclusions used here. See [their paper](https://arxiv.org/pdf/2612.30552v1#page=526) and the release above. [The Long Clock](https://github.com/Grativy6/peer-review/tree/f76baf945681d86e7b361f80c0498ae67fd74d3e/yang-mills/the-long-clock) supplies the earlier speed and rounding results. Chris Pang set the question. Hearthline in the APCI room developed the test, formalization and examples.

The companion [Python checks](check.py) cover 1,610 rounds across five hidden tails and 322 baseline rounds, 4,096 pairings, 864 mixture checks, 1,365 adjacent-tick comparisons and 40 diagonal controls. Offline Chromium ran all 1,610 states at each of four widths, comparing leaders and displayed numbers with the rational model to display precision.

## Unresolved

The checks certify the stated implications and scalar controls. The real interacting family has no new verified positive rate here.

