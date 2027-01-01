# Replaying The Whole Ring

[Study](README.md) · [Proof map](MAP.md) · [Full output](replay.txt) · [Manifest](SHA256SUMS)

The Wilson argument in [Energy](ENERGY.md) and the geometry and probability estimates in [Box](BOX.md) require mathematical review. The proof kernels check the group identities, quaternion action, scalar estimates and analytic implications listed in the map. The application to continuum observables depends on the premises in [Endpoint](END.md).

## Offline file and route checks

In this folder use Python 3.11 or later with assertions enabled. Preserve the original file bytes, including line endings.

~~~sh
python3 -B replay.py --check-only
python3 -B routes.py
~~~

The first command verifies the listed file hashes, seven pinned proof sources and declaration lists. Compare the manifest to the published revision.

[The exact reconstruction test](routes.py) uses a finite quaternion subgroup and exact matrix arithmetic. It checks 5,216 distinct spatial rings with 350 links apiece and 13,856 spacetime rings with 352 links apiece. In each test it keeps drawing the discrete inputs until it has invertible matrices. It checks 81 closed words per box, including reverse traversals. [Recorded results](routes.txt). This checks the geometry and decoder on these examples. The almost-sure claim for the continuous Wilson measure uses absolute continuity, established separately in the hand argument.

## Kernel replay

Use Lean 4.36.0 with leanchecker, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and Rocq 9.3.1 with Stdlib and rocqchk. From the prepared Mathlib project set the path to the study and choose a new or empty output directory outside the study.

~~~sh
study=/absolute/path/to/the-whole-ring
lake env python3 -B "$study/replay.py" --out /absolute/path/to/new-output
~~~

The [public runner](replay.py) checks sources and reports before confirming kernel replay. Lean uses trust level zero with warnings as errors. Expect 27 Lean reports, including 16 with Rocq counterparts. The group identities in Banks use propext and the other Lean reports use propext, Classical.choice and Quot.sound. Six Rocq reports are closed. The others use the real-number decision and functional extensionality dependencies shown in the output, with two additional classical assumptions for the exponential estimates. Rocq assumptions are matched by print order. Corresponding statements were compared by hand.

We reused prepared Mathlib and Stdlib dependencies. The script requires no earlier Wilson build. A fresh network installation remains untested.
