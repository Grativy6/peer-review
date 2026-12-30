# What the replay checks

[Study](README.md) · [Proof map](MAP.md) · [Twelve paired statements](PAIR.md) · [Wilson log](replay.txt) · [Scalar log](pair.txt)

The recorded Wilson run rebuilt 31 predecessor modules and 20 modules from this study against prepared dependencies. Its 59 new reports include nine from Peach and Room. The separate paired run checked those nine again and added three from Column. The union is **62 distinct Lean reports in 21 modules**, including 12 with Rocq counterparts. The public Wilson runner includes Column directly.

The [growing-box theorem](Growing.lean#L40) bounds the size of compatible tests across volumes at a fixed mesh. A positive lower bound for their signed agreement with the full signal remains open. The scalar comparison and finite sums have proofs in both systems. The Wilson-specific construction and physical implications are Lean-only.

## Check the download

With Python 3.11 or later, run this from the extracted study folder.

~~~sh
python3 -B replay.py --check-only
~~~

This checks the files listed in the included SHA256SUMS and the Lean module list offline. For provenance, compare the checksum list to the published revision. The hash check alone performs no proof replay.

## Twelve pairs

Use Lean 4.36.0 with leanchecker and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, plus Rocq 9.3.1 with Stdlib and rocqchk on PATH. From the Mathlib project with the needed imports built, set the absolute path and run

~~~sh
study=/absolute/path/to/after-any-step
lake env python3 -B "$study/pair.py"
~~~

The [paired runner](pair.py) needs only the extracted packet and these tools. It verifies the six source hashes and compiles Peach with Pear, Room with Room, then Column with Column. Each module is checked by leanchecker or rocqchk. Rocq reports ClassicalDedekindReals.sig_forall_dec and FunctionalExtensionality.functional_extensionality_dep. See [PAIR.md](PAIR.md) for the hand comparison of domains, hypotheses and conclusions. A successful run checks each proof in its own system.

## Wilson replay

Use the [sibling studies at fa25803](https://github.com/Grativy6/peer-review/tree/fa25803a3454c549d80cdcfd13c468f10125998c/yang-mills), the compiled [Wilson release v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), Lean and Mathlib as above. The [All at Once setup](https://github.com/Grativy6/peer-review/blob/fa25803a3454c549d80cdcfd13c468f10125998c/yang-mills/all-at-once/VERIFY.md#reproduction) covers the release build and required imports. Preserve source bytes, including line endings.

From the compiled Wilson project root, set the two paths and run

~~~sh
study=/absolute/path/to/after-any-step
reviews=/absolute/path/to/peer-review/yang-mills
lake env python3 -B "$study/replay.py" --project "$PWD" --reviews "$reviews"
~~~

In a full checkout, omit `--reviews` to use the folder above the study. The [runner](replay.py) pins the three predecessor manifests, checks their listed files and verifies the All at Once inventory, the release inputs and 134 earlier client sources. By default it rebuilds those 134 clients first.

For a shorter replay, add `--prepared` with the compiled earlier client directories on `LEAN_PATH` alongside the project dependencies. This mode trusts the supplied earlier objects after verifying source hashes. Both modes rebuild the 31 immediate predecessor modules and the 21 study modules in a fresh directory. Expect 114 predecessor reports and 62 new reports. Lean runs with trust level zero, warnings as errors and leanchecker. Both runners accept only propext, Classical.choice and Quot.sound in Lean axiom lists.
