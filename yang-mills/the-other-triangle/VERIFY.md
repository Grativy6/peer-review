# Replay and proof boundary

[Study](README.md) · [Analytic proof](PROOF.md) · [Wilson result](WILSON.md) · [Controls](SCOPE.md) · [Map](MAP.md)

## Offline controls

Use Python 3.11 or later. Run `python3 -B verify.py` in the unpacked study for manifest checks and the exact rational controls. Open the included explore.html locally or [play online](https://grativy6.github.io/peer-review/yang-mills/the-other-triangle/explore.html). The interface uses ordinary floating-point display values. The browser check covers 101 slider positions, six coupling choices and both orders at each of four widths.

## Lean clients

Use the compiled [Shabir, Gunara and Faizal v1.0.0 release](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), revision 146, Lean 4.36.0 and the project's Mathlib pin fc4f59e577feb1a4956671bc04ac18aaaf8cd842. [Earlier setup and compiler instructions](https://github.com/Grativy6/peer-review/blob/c1924c10012f05aa6b243e53c7c2eee13878357e/yang-mills/one-more-tick/VERIFY.md). Use the earlier clients at [c1924c1](https://github.com/Grativy6/peer-review/tree/c1924c10012f05aa6b243e53c7c2eee13878357e/yang-mills). Run in Bash from the compiled upstream Lean project root. Skip the cache step when the imports are present.

```sh
study=/absolute/path/to/the-other-triangle
previous=/absolute/path/to/peer-review/yang-mills
mapfile -t imports < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["mathlib"], sep="\n")' "$study/inventory.json")
lake exe cache get "${imports[@]}"
lake env python3 -B "$study/verify.py" --lean --project "$PWD" \
  --tick "$previous/one-more-tick" --whisper "$previous/the-cost-of-a-whisper"
```

The [inventory](inventory.json) records 394 release source hashes, the package manifest, the 132 directly referenced Mathlib modules in the scanned import closure, and the earlier and new clients. The runner checks the existing upstream build inputs, recompiles the three One More Tick and eleven Cost of a Whisper clients needed here, and builds ten new files. It checks names and axiom sets in the reports, then asks the bundled kernel checker to replay the clients. All 24 client replays passed using prepared dependencies. The 52 new reports use only subsets of propext, Classical.choice and Quot.sound. Network installation from scratch was not repeated.

| Module | Reports | Content |
|---|---:|---|
| [Across](Across.lean) | 6 | Scalar cost and integrating factor for the one-direction comparison |
| [TurnBack](TurnBack.lean) | 7 | Log convexity of positive returns and ceiling errors |
| [LateTest](LateTest.lean) | 4 | Conditional single-direction comparison |
| [BothWays](BothWays.lean) | 6 | Gradient cancellation, mixed pairing and per-time bound |
| [PairedRate](PairedRate.lean) | 8 | Late-step comparison, sufficient and exact scalar prices |
| [OneFunction](OneFunction.lean) | 4 | Bochner average, reciprocal integral and sharp estimate |
| [Calibration](Calibration.lean) | 5 | Normalized chord, Gaussian completion, heat identity on given derivatives, pairing and curvature arithmetic |
| [Scale](Scale.lean) | 5 | Fixed functions, one test per word, common positive bound and fixed failure witness |
| [PairTorus](PairTorus.lean) | 1 | Actual Wilson steps and conditional continuum conclusion |
| [GaussianCheck](GaussianCheck.lean) | 6 | Nonempty equality data for every positive parameter pair and strong-coupling arithmetic |

The Gaussian identity on derivatives is an algebraic check. Existence of the physical functions, differentiation and integration in the ambient space, conditional disintegration, Bochner curvature comparison on the gauge group and thermodynamic identification of the fields are outside the checked Lean chain. The [written analysis](WILSON.md) distinguishes the finite stationary result from the missing scale estimate.

The exact [control program](check.py) covers five Gaussian correlations, eight Hermite degrees and 33 positions per profile, 128 ceiling and late-return checks, and 120 substitutions in the strong-coupling size bound. A finite grid of tests is separate evidence from the universal conditional implications.
