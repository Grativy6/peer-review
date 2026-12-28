# Replay the wrong-column test

[Review](README.md) · [Calculation](proof.md) · [Source conventions](sources.md)

## Quick replay

Play [The Wrong Column Wins](https://grativy6.github.io/peer-review/the-wrong-column/explore.html) online or open `explore.html` in the [unpacked review](https://github.com/Grativy6/peer-review/raw/refs/heads/main/the-wrong-column.zip). It needs a browser with BigInt and works offline. Start at four places, compare **Exact** and **Display only** with **Store & reuse**, then change only V24. The bars use absolute error against the original target. The nudge is a separate intervention.

From this directory with Python 3.11 or newer, run

```sh
python3 -B check.py
```

All arithmetic uses integers or exact fractions. The script computes the reference answers by inverting the series for $(e^x-1)/x$, separately expands the products from equation (8), and checks the binomial form. It tests each precision from 1 through 18 under all 64 floor/ceiling choice strings. One store is exact so there are 32 distinct runs per precision. The fifth outputs share the same prefix. The choices may differ at the final store. It checks both response ranges after nudging V24, the six default cases, the sharp example and a scale-210 control. Pass a new JSON filename as the only argument for the observed table.

## Kernel replay

Use Lean 4.32.1 as pinned in [lean-toolchain](lean-toolchain). Only the Lean standard library is required. In a fresh unpacked directory the following shell commands elaborate the source and replay the compiled module.

```sh
lean --version
lean -j 1 -R . -o WrongColumn.olean WrongColumn.lean
LEAN_PATH="$PWD" leanchecker --verbose WrongColumn
```

In PowerShell use `$env:LEAN_PATH = (Get-Location).Path` for that session before running `leanchecker --verbose WrongColumn`. Check the exit statuses and look for the module name in the replay. The source prints dependency reports for fourteen declarations. The observed sets were empty or subsets of the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| Declaration in [WrongColumn.lean](WrongColumn.lean) | Coverage |
|---|---|
| `coefficient`, `exact_control` | Signed rational arithmetic for the two coefficient readings and the equal stored values |
| `margin`, `decimal_grid`, `wrong_column_wins` | Opposite error signs and the lower bound for every allowed pair, including all positive decimal precisions |
| `sharp`, `other_grid` | Witness to equality in the bound and a grid where the reads agree |
| `nearest_run`, `shift`, `six_places`, `first_six`, `four_places` | Nearest rounding satisfies the model, a translation identity and the decimal cycle |
| `tap`, `tap_nearest` | Disjoint response intervals and the exact fifteen-tick response for nearest rounding |

The Lean file formalizes the first five explicit signed rows and their storage constraints. The manual mapping from the paper to those rows is in [the derivation](proof.md), with independent finite checks in Python. The kernel does not identify the historical author’s intended machinery, validate a transcription automatically or execute the web page.

