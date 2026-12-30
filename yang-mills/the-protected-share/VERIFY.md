# Replaying The Protected Share

[Study](README.md) · [Matched claims](PAIR.md) · [Proof map](MAP.md) · [Paired output](pair.txt) · [Wilson output](replay.txt)

There are **76 distinct new Lean reports**. The 29 Lean–Rocq pairs cover 14 noisy-crowd results and 15 numerical comparisons. The Wilson run includes those 15 comparisons and 47 further Lean reports. The new files carry no new axioms. Comparing the meanings of the two languages is a human check.

## Packet

Use Python 3.11 or later. Preserve original line endings. Run this in the study directory to check the manifest and proof inventories without compiling anything.

~~~sh
python3 -B replay.py --check-only
~~~

Compare [SHA256SUMS](SHA256SUMS) with the published revision for provenance. For the proofs use Lean 4.36.0 with leanchecker, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and, for the paired files, Rocq 9.3.1 with Stdlib and rocqchk. The sibling studies are pinned to [this revision](https://github.com/Grativy6/peer-review/tree/c7dafa6ad71c99f194fabc96bc05cb0295b23c6d/yang-mills). With a full repository checkout both scripts default to the parent directory of the study for these dependencies.

## Lean and Rocq

The paired route needs just [Who Changed the Answer?](https://github.com/Grativy6/peer-review/raw/c7dafa6ad71c99f194fabc96bc05cb0295b23c6d/yang-mills/who-changed-the-answer.zip) extracted as who-changed-the-answer in the reviews directory. From a prepared Mathlib project, set the paths and run

~~~sh
study=/absolute/path/to/the-protected-share
reviews=/absolute/path/to/peer-review/yang-mills
lake env python3 -B "$study/pair.py" --reviews "$reviews"
~~~

The [runner](pair.py) checks the paired sources, compiles five prior and seven current file pairs in a temporary directory, checks the ordered names and printed assumptions, and runs both kernel checkers. Expect 30 preceding and 29 new paired results. The Rocq report includes ClassicalDedekindReals.sig_forall_dec and FunctionalExtensionality.functional_extensionality_dep. The density comparison also uses ClassicalDedekindReals.sig_not_dec and Classical_Prop.classic.

## Wilson application

Use the full set of sibling studies and a compiled [Wilson v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0) project with [the preparation described here](https://github.com/Grativy6/peer-review/blob/c7dafa6ad71c99f194fabc96bc05cb0295b23c6d/yang-mills/all-at-once/VERIFY.md#reproduction). From the compiled project root with the two paths above set, run

~~~sh
lake env python3 -B "$study/replay.py" --project "$PWD" --reviews "$reviews"
~~~

The [Wilson runner](replay.py) checks five predecessor manifests, the All at Once inventory, release inputs and 134 earlier client sources. By default it rebuilds those clients. For the recorded replay we used the optional `--prepared` flag, trusting those already compiled objects on `LEAN_PATH` after checking their source pins. Both modes rebuild 61 immediate predecessor modules (201 reports) and 21 current modules (62 reports) with leanchecker in a fresh directory.

Both runners use Lean with trust level zero and warnings as errors. Reported Lean assumptions are subsets of propext, Classical.choice and Quot.sound. The recorded checks used prepared dependencies. A clean upstream installation is untested. The Wilson lower bound in [the final test](Narrow.lean) is a hypothesis.
