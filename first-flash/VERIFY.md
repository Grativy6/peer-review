# Replay the two checks

[Review](report.md) · [Pulse experiment](https://grativy6.github.io/peer-review/first-flash/explore.html) · [Proof](proof.md) · [PECAN handoff](PECAN.md)

## 1. Printed characteristic curves

[John Bardeen and Walter H. Brattain, Physical Review 74, 230–231 (1948)](https://doi.org/10.1103/PhysRev.74.230). [University-hosted two-page scan](https://www.eletrica.ufpr.br/mehl/materiais/documentos/PhysRev.74.230.pdf). Figure 2 appears at upper right on p. 230. The approximate relation, current-gain definition and amplification reports appear in the left column of p. 231. Neighboring letters are outside the review.

The PDF and all figure pixels are excluded from the packet. To recompute from the six recorded ink spans alone, use Python 3.10 or newer.

~~~sh
python3 -B figure.py
~~~

To repeat the pixel check, obtain the linked scan as `letter.pdf`. The inspected SHA-256 was `5e314b86a91e577b047c597ce8dfc94be650e2a5ca5c5affcebb1b3abd789861`. In a scratch folder with Poppler available, run

~~~sh
pdftoppm -f 1 -l 1 -r 268 -x 1145 -y 434 -W 790 -H 1090 -gray -singlefile letter.pdf graph
python3 -B /path/to/first-flash/figure.py graph.pgm
~~~

Poppler 26.11.0 produced PGM SHA-256 `0f5667ef0fa90de9dc836984bf830666fff515eb2f40717c8039b1b8dec87fb0`. Other rasterizers or versions can place boundaries differently. The optional input check reports raster agreement and tests the exact six spans. If they differ, review the calibration and the line choices before comparing arithmetic.

Coordinates start at zero at upper left. Horizontal ticks from 0 to 3.5 mA lie near columns 81 to 728. Vertical ticks from 5 to 0 mA lie near rows 44 to 958. Only the common vertical scale enters the resistance calculation. We selected three readable cuts across solid curves by hand, checked their labels visually and used the midpoint of each contiguous run of pixels below gray value 128 in a local 41-pixel search window.

| Column | Emitter voltage in mV | Ink rows, inclusive | Gap, px | Range under local re-reading, px |
| ---: | --- | --- | ---: | ---: |
| 220 | 300, 500 | 563–574 and 916–923 | 351 | 347–354 |
| 408 | 300, 500 | 153–160 and 559–565 | 405.5 | 404–406 |
| 520 | 500, 700 | 346–352 and 818–825 | 472.5 | 471–473.5 |

The last column tries offsets −3 through +3 at thresholds 64, 128 and 192. The separate ten-pixel stress test in [Paper.lean](Paper.lean) allows each endpoint to move independently by ten pixels. Neither accounts for every possible scan deformation, curve interpolation choice or experimental error. The voltage-step minimax uses exact rational arithmetic after the picks. It is not a fit to raw current measurements.

## 2. Signal example

Open [the experiment](https://grativy6.github.io/peer-review/first-flash/explore.html). Start with the full pulse, choose **Short**, reveal the signed test, and move from 31 to 32. Browser checks exercised all 17 short-pulse settings, the initial two-interval control, signed-test control, darkness and reset.

~~~sh
python3 -B pulse.py
~~~

The script computes autocorrelations directly and convolves unit-width, double-width and triple-width inputs with every nonnegative integer tap triple whose sum is between 1 and 36 inclusive. Autocorrelation equality fixes the squared magnitude by its cosine expansion. There are 9,138 triples and 4,352 distinct autocorrelation records. Twenty-four records admit opposite decisions on this integer grid. Integer restrictions can exclude real partners. The real criterion is proved separately.

See [R. Beinert and G. Plonka, Theorem 2.3](https://num.math.uni-goettingen.de/plonka/pdfs/Beinert_Plonka.pdf#page=6) for the finite convolution ambiguity. We use its elementary two-factor example and verify the magnitude identity directly. No novelty claim for magnitude ambiguity or for the threshold classification.

## 3. Lean replay

The four modules use Lean 4.34.1 with [Mathlib v4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). From a prepared Mathlib project, supply the path of this review’s script.

~~~sh
lake env python3 -B /path/to/first-flash/replay.py
~~~

With Lean on PATH and the compiled dependencies on LEAN_PATH, the tested direct command is `python3 -B replay.py`. The script makes no downloads, uses fresh output, disables automatic implicit parameters and treats warnings as errors. All 13 printed declarations reported only `propext`, `Classical.choice` and `Quot.sound`. No independent kernel ran.

* [Paper.lean](Paper.lean) checks the exact inverse-branch implication and the minimax statements for the chosen coordinates.
* [FirstFlash.lean](FirstFlash.lean) checks the power formula in cosine coordinates, the long-pulse inequality and the one-bit rule.
* [Boundary.lean](Boundary.lean) proves both directions of the ambiguity criterion for real nonnegative taps and the complete three-triple example.
* [Check.lean](Check.lean) tests both endpoints and reports the axioms.

The Fourier interpretation, ideal time-domain convention and mapping from the drawing to numbers are written arguments. No device behavior is assumed in the Lean imports.
