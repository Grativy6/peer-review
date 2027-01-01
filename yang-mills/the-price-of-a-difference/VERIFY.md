# Replay The Price of a Difference

[Study](README.md) · [Map](MAP.md) · [Order test](ORDER.md) · [Output](replay.txt) · [Manifest](SHA256SUMS)

The recorded check has 21 new Lean reports. Twelve have Rocq counterparts. [Energy](Energy.lean) treats a linear operator on a subspace. [WilsonLead](WilsonLead.lean) retains the hypotheses from Standing Room Only. The common positive bound remains open. The field dilation, the cosine calculation and the identification of the longer path statistics are hand arguments.

## Offline checks

Use Python 3.11 or later with assertions enabled, preserving the original line endings. From this directory run

~~~sh
python3 -B replay.py --check-only
python3 -B verify.py
python3 -B fock.py
~~~

The first command verifies listed hashes, nine proof files and the expected declarations. Compare the manifest with the published revision. [Finite checks](verify.py) run exact rational and integer examples with a fixed random seed. [Output](finite.txt) includes 120 reversible chains, 6,561 local comparisons and 1,616 two-state histories. [The numerical control](fock.py) removes level zero and integrates the first 48 excited oscillator wavefunctions on a grid. [Numerical output](fock.txt) concerns a single quadrature. Floating-point roundoff can vary. None of these commands replays a proof.

## Kernel checks

Use Lean 4.36.0 with leanchecker and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Rocq 9.3.1 with Stdlib and rocqchk, and the compiled [Wilson v1.0.0 release](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0). See [the prior setup](https://github.com/Grativy6/peer-review/blob/6cef6d3bbe8b0773a4baffa2d7c5022fd716fef7/yang-mills/all-at-once/VERIFY.md#reproduction) for toolchain and release details. The earlier [review 21 directories](https://github.com/Grativy6/peer-review/tree/6cef6d3bbe8b0773a4baffa2d7c5022fd716fef7/yang-mills) include the pinned inventory and the 86 predecessor modules.

From the compiled Wilson root set paths to this study, its siblings and a new or empty output directory outside the study.

~~~sh
study=/absolute/path/to/the-price-of-a-difference
reviews=/absolute/path/to/peer-review/yang-mills
out=/absolute/path/to/new-replay
lake env python3 -B "$study/replay.py" --project "$PWD" --reviews "$reviews" --out "$out"
~~~

By default [the runner](replay.py) rebuilds the 86 earlier clients in dependency order. The recorded run used the additional flag `--prepared`, trusting already compiled clients on `LEAN_PATH` after checking their sources and presence. Both modes check the release inputs and compile all nine study sources into the output directory. A clean upstream install and the full default predecessor rebuild in this runner are untested.

Lean runs at trust level zero with warnings as errors and leanchecker. The reported dependencies are subsets of propext, Classical.choice and Quot.sound. Rocq prints assumptions, followed by rocqchk. The paired reports use ClassicalDedekindReals.sig_forall_dec and FunctionalExtensionality.functional_extensionality_dep. Matching names and counts supplement the manual comparison of theorem statements.
