# Evidence and replay

[Read](README.md) · [Map](MAP.md) · [Lean output](replay.txt) · [Controls](control.txt)

The recorded run rebuilt the ten predecessor modules and eight new ones with prepared dependencies. The new modules produced 22 assumption reports. The hand proof on two trees is separate. The exact [finite controls](control.py) cover 256 binary signals in six orders and two weighting laws. Only the uniform law is used for the full variance identity. The depth-60 check evaluates rational bounds.

## Reproduce the checks

From the extracted folder with Python 3.11 or later, run

~~~sh
python3 -B replay.py --check-only
python3 -B control.py
~~~

The first command verifies the packet against its own checksum list offline. The second runs exact finite controls. Neither command invokes Lean. For independent provenance, compare the packet or its checksum list with the published revision.

## Lean replay

Use [the sibling studies at 4ef1f6e](https://github.com/Grativy6/peer-review/tree/4ef1f6e09f0c3ed2593cf9f6ed9ecd4324b9bfe3/yang-mills), the compiled [Wilson release v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), Lean 4.36.0 with leanchecker, and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The [All at Once setup](https://github.com/Grativy6/peer-review/blob/4ef1f6e09f0c3ed2593cf9f6ed9ecd4324b9bfe3/yang-mills/all-at-once/VERIFY.md#reproduction) covers the release build and required imports. Preserve file bytes, including line endings.

From the compiled Wilson project root, set the two paths and run

~~~sh
study=/absolute/path/to/when-the-switch-hardly-ever-matters
reviews=/absolute/path/to/peer-review/yang-mills
lake env python3 -B "$study/replay.py" --project "$PWD" --reviews "$reviews"
~~~

In a full checkout, omit `--reviews` to use the folder above the study. The [runner](replay.py) pins the SHA-256 digest of the predecessor’s manifest and verifies the files it lists, the All at Once inventory, the release sources and 134 earlier client sources. The default route rebuilds those 134 clients, then the ten modules of *What the Switches Can Hear* and the eight new modules. It requires 50 predecessor and 22 new declaration reports. Every module rebuilt goes through leanchecker. Recorded axiom dependencies must lie within propext, Classical.choice and Quot.sound.

For a shorter run, put the 134 earlier compiled client modules on `LEAN_PATH` alongside the project dependencies and add `--prepared`. This mode checks the earlier source hashes but trusts those compiled objects. Both modes rebuild all 18 modules in the two packets in a fresh temporary directory. The compiled Wilson release and Mathlib dependencies are prerequisites in either mode.
