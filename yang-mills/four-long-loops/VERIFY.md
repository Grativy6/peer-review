# Replaying Four Long Loops

[Study](README.md) · [Statement map](MAP.md) · [Kernel output](replay.txt) · [Manifest](SHA256SUMS)

The Wilson calculations in [the conditional estimate](PROOF.md) and [the return argument](RETURN.md) are hand proofs. The kernels check the listed group, quaternion, polynomial, scalar and Hilbert-space results used in those calculations. The checks need no compiled Wilson project.

## Packet and numerical checks

From this study directory with Python 3.11 or later and assertions enabled, run

~~~sh
python3 -B replay.py --check-only
python3 -B geometry.py
python3 -B jet.py
~~~

The first command verifies the listed file hashes, seven source revisions and target names. Preserve original line endings and compare the manifest against the public revision. This step does not compile proofs.

[Geometry](geometry.py) tests explicit lattice routes, mark conflicts, signed quaternion controls and the conditional error calculation with rational inputs. [Output](geometry.txt). [Taylor coefficients](jet.py) checks six examples by exact polynomial expansion. [Output](jet.txt). These controls do not sample an interacting field.

## Lean and Rocq

In a prepared Mathlib project at fc4f59e577feb1a4956671bc04ac18aaaf8cd842, use Lean 4.36.0 with leanchecker plus Rocq 9.3.1 with Stdlib and rocqchk on PATH. Set the path to this study and a new or empty output directory outside it.

~~~sh
study=/absolute/path/to/four-long-loops
lake env python3 -B "$study/replay.py" --out /absolute/path/to/new-output
~~~

[The runner](replay.py) checks source hashes, runs both compilers, checks the reports and invokes both kernel checkers. Lean uses trust level zero with warnings as errors. Expect 23 Lean reports, 19 with Rocq counterparts. The group identity routes uses propext in Lean and is closed under the global context in Rocq. The other Lean reports use propext, Classical.choice and Quot.sound. The other Rocq reports list ClassicalDedekindReals.sig_forall_dec and FunctionalExtensionality.functional_extensionality_dep. Correspondence of statements was reviewed by hand. This run used prepared Mathlib and Stdlib dependencies. Cold installation remains untested.
