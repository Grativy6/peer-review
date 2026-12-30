# Replay · Eight trials v1

[Card 1](card-1.txt) · [Card 2](card-2.txt) · [Facilitator notes](PROTOCOL.md) · [Answer key](README.md)

## Finite checks

With Python 3.11 or later, unpack the release and run the following command from this folder.

```sh
python3 -B check.py
```

The script reads the two cards, the fixture and the Lean data definitions. It checks IDs, predictions and probabilities against the synthetic fixture. Arithmetic uses integers and exact fractions. Supply a new filename, for example `python3 -B check.py result.json`, to keep the computed table. For a byte comparison use `sha256sum -c SHA256SUMS` if available.

The direct score calculation checks the count formulas on all 70 placements with four high reports, then the 36 also satisfying Card 1. It enumerates all 1,296 ordered pairs under Card 1 and checks the one-step shift. There is no random sampling. The finite test exercises the stated fixture only.

## Lean kernel

[Eight.lean](Eight.lean) imports Std. It uses [Lean 4.32.1](lean-toolchain) and needs no external mathematical library. From a clean unpacking with the pinned tools available, run

```sh
lean --version
lean -j 1 -R . -o Eight.olean Eight.lean
LEAN_PATH="$PWD" leanchecker --verbose Eight
```

In PowerShell set `$env:LEAN_PATH = (Get-Location).Path` in that shell before calling `leanchecker --verbose Eight`. Verify that the module was replayed and that there are nine dependency reports. Each is empty or a subset of `propext`, `Classical.choice` and `Quot.sound`.

| Statement | Scope |
|---|---|
| `accounting` | General hit-count identity and squared loss for two stated probability levels |
| `totals` | The summary forces eight trials, four hits and four high forecasts |
| `sufficient`, `calibrated_iff` | The joint count fixes both groups, the gap and Brier score on this domain |
| `identical_view`, `paired` | The two explicit histories have one visible summary and different joint outcomes |
| `comparison_unreadable` | No deterministic reader can always decide the strict gap comparison from the two summaries |
| `five_cases` | All five counts occur with the same summary |
| `shifted` | The two probability lists differ by a one-position rotation |

Here `gap8` is eight times the gap on the specified balanced record. Each per-event squared loss is scaled by 16. On eight trials the Brier score is `loss / 128`. The formal results concern the arithmetic of supplied lists. They do not establish the timing, provenance or validity of a real prediction log. The hand calculation gives the bit counts. The browser and Markdown are checked separately.

