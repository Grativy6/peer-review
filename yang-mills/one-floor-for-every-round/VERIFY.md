# What the replay checks

[Statement](README.md) · [Map](MAP.md) · [Recorded Lean run](replay.txt) · [Exact controls](control.txt)

The recorded run compiled 18 predecessor modules and 13 new modules with prepared dependencies. The 42 new reports include the [fixed-site result](Winners.lean#L38), the [vanishing guarantee](Refinement.lean#L66) and the [charge lost in pooling](Ledger.lean#L32). The finite proof permits a different combination and plan for each pair. It does not establish the physical mass gap.

The separate [Python control](control.py) uses exact fractions on four signs, three signals, all 729 directed permission patterns and two weighting laws. Its 4,374 comparisons check the decomposition of the isolated readings in the sign model. No Wilson samples enter that control.

## Reproduce the checks

From the extracted folder with Python 3.11 or later, run

~~~sh
python3 -B replay.py --check-only
python3 -B control.py
~~~

The first command verifies the packet against its own checksum list offline. The second runs exact finite controls. Neither command invokes Lean. For independent provenance, compare the packet or its checksum list with the published revision.

## Lean replay

Use [the sibling studies at 5fce4b2](https://github.com/Grativy6/peer-review/tree/5fce4b24c27c1005ab3c3995942e18cef0933773/yang-mills), the compiled [Wilson release v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), Lean 4.36.0 with leanchecker, and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The [All at Once setup](https://github.com/Grativy6/peer-review/blob/5fce4b24c27c1005ab3c3995942e18cef0933773/yang-mills/all-at-once/VERIFY.md#reproduction) covers the release build and required imports. Preserve file bytes, including line endings.

From the compiled Wilson project root, set the two paths and run

~~~sh
study=/absolute/path/to/one-floor-for-every-round
reviews=/absolute/path/to/peer-review/yang-mills
lake env python3 -B "$study/replay.py" --project "$PWD" --reviews "$reviews"
~~~

In a full checkout, omit `--reviews` to use the folder above the study. The [runner](replay.py) pins both predecessor manifests, verifies their listed files, checks the All at Once inventory and verifies release inputs and 134 earlier client sources. The default route recompiles those 134 clients first.

For a shorter replay, put the 134 earlier compiled modules on `LEAN_PATH` alongside the project dependencies and add `--prepared`. This route still checks the earlier source hashes but trusts the corresponding objects. Both routes require the compiled Wilson release and Mathlib dependencies.

Both routes build and replay the 18 modules of the two immediate predecessor packets and the 13 new modules in a fresh temporary directory. Expect 72 predecessor reports and 42 new reports. The runner checks the declaration names and allows only propext, Classical.choice and Quot.sound in the axiom reports. Lean runs at trust level zero with warnings as errors, followed by leanchecker.
