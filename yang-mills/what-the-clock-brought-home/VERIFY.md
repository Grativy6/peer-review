# Checking What the Clock Brought Home

[Argument](README.md) · [Statement map](MAP.md) · [Recorded output](replay.txt) · [Runner](replay.py)

Start in this study directory. Use Python 3.11 or later and keep the published line endings.

~~~sh
python3 -B replay.py --check-only
~~~

This checks the listed hashes, both proof revisions and the declaration lists. Compare [the manifest](SHA256SUMS) with the published revision. It does not run either prover.

## Kernel replay

From a compiled Mathlib project at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 using Lean 4.36.0, place leanchecker, Rocq 9.3.1 with Stdlib, and rocqchk on PATH. Set the study location and an empty or new output path outside it.

~~~sh
study=/absolute/path/to/what-the-clock-brought-home
lake env python3 -B "$study/replay.py" --out /absolute/path/to/empty-output
~~~

The runner copies only the proof sources to that output directory. Lean checks with trust level zero and warnings as errors, followed by leanchecker. Rocq compiles Steady.v, prints assumptions and rechecks the result with rocqchk. Expect four paired statements and one additional integral theorem in Lean. We compared the meanings by hand.

Lean reports subsets of propext, Classical.choice and Quot.sound. Rocq reports ClassicalDedekindReals.sig_forall_dec and FunctionalExtensionality.functional_extensionality_dep. We used prepared dependencies. A cold installation remains untested.

The formal comparison concerns averaging nonnegative convex sequences. The classical field, limiting example and spectral interpretation use hand calculations. No proof of a positive physical Yang–Mills mass gap is claimed.
