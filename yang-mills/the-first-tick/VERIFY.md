# Replaying The First Tick

[Study](README.md) · [Proof scope](MAP.md) · [Interacting comparison](PROOF.md) · [Numbers](NUMBERS.md)

**What remains on paper.** The Wilson-to-Gaussian comparison, Fourier identification, fractional interpolation and derivation of the quadrature error require mathematical review. The kernels verify the implications from stated hypotheses, including passage from fixed-lag agreement to a moving physical clock. A successful replay alone does not establish those hypotheses.

## Offline packet and arithmetic

Use Python 3.11 or later, without optimization flags. From this folder run

~~~sh
python3 -B replay.py --check-only
python3 -B walk.py 1536
python3 -B half.py
python3 -B check.py
~~~

The first checks listed hashes, the six proof sources and declaration lists. Compare [the manifest](SHA256SUMS) with the published revision. Preserve original line endings. The [walk count](precise.txt) and [half-time endpoints](half.txt) use integer arithmetic. They can take several minutes. [Independent finite controls](checks.txt) include floating-point comparisons. They are checks of the limiting model. None of these commands simulates the Wilson law or runs the kernels.

## Proof replay

Use Lean 4.36.0 with leanchecker in a prepared Mathlib project at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and place Rocq 9.3.1 with Stdlib and rocqchk on PATH. From the Mathlib root set the path to the study and choose a new or empty output directory outside the study.

~~~sh
study=/absolute/path/to/the-first-tick
lake env python3 -B "$study/replay.py" --out /absolute/path/to/new-output
~~~

[The runner](replay.py) checks the sources, runs both compilers, checks assumptions and replays the resulting modules with leanchecker and rocqchk. [Expected output](replay.txt) includes 21 Lean reports, ten with Rocq counterparts. The meaning of corresponding statements was compared by hand. Lean runs at trust level zero with warnings as errors. Reported dependencies are within propext, Classical.choice and Quot.sound. Rocq reports ClassicalDedekindReals.sig_forall_dec and FunctionalExtensionality.functional_extensionality_dep. The recorded checks used prepared Mathlib and Stdlib dependencies. A cold install is untested.
