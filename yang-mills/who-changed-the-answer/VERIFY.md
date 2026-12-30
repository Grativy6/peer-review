# What the replay checks

[Study](README.md) · [Proof map](MAP.md) · [Paired statements](PAIR.md) · [Wilson log](replay.txt) · [Paired log](pair.txt)

The study has **62 distinct Lean reports in 16 modules**, of which 44 have Rocq counterparts. The counts overlap.

| Route | Reports | Scope |
| --- | ---: | --- |
| [Paired runner](pair.py) | 44 in 9 pairs of files | 33 hidden-sign claims and 11 row and share claims |
| [Wilson runner](replay.py) | 25 in 9 Lean files | 7 repeated from Rows and Shares, plus 18 additional Wilson results |

[Always.lean](Always.lean) gives a positive protected row on a compatible plan at each delay. Its size can depend on the box and the delay. A volume-independent lower bound on the protected fraction remains open. The hidden-sign example uses different dynamics. [Boundary.md](Boundary.md) includes a hand argument outside the kernel checks.

## Check the packet

Use Python 3.11 or later. From the extracted folder run

~~~sh
python3 -B replay.py --check-only
~~~

This verifies the listed file digests and the Lean and Rocq source inventories offline. It performs no proof replay. For provenance compare the manifest with the published revision. Preserve the original bytes, including line endings.

## Lean and Rocq together

Use Lean 4.36.0 with leanchecker and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, plus Rocq 9.3.1 with Stdlib and rocqchk on PATH. From the prepared Mathlib project, set the study path and run

~~~sh
study=/absolute/path/to/who-changed-the-answer
lake env python3 -B "$study/pair.py"
~~~

This route needs only the extracted packet and the indicated tools and libraries. It checks the 18 source digests, compiles each pair in dependency order and verifies matching report names. Lean uses trust level zero, warnings as errors and leanchecker. Rocq prints assumptions for every target and rocqchk replays all nine modules. The expected Rocq assumptions are ClassicalDedekindReals.sig_forall_dec and FunctionalExtensionality.functional_extensionality_dep. Both runners allow only propext, Classical.choice and Quot.sound in Lean axiom lists. Each kernel checks its own language. [PAIR.md](PAIR.md) compares the meanings by hand.

## Wilson chain

Use the [sibling studies at 62d32d2](https://github.com/Grativy6/peer-review/tree/62d32d20b1a98e30c4de99da0530d433badfac15/yang-mills), the compiled [Wilson release v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), Lean and Mathlib as above. See the [All at Once setup](https://github.com/Grativy6/peer-review/blob/62d32d20b1a98e30c4de99da0530d433badfac15/yang-mills/all-at-once/VERIFY.md#reproduction) for the release and Mathlib imports.

From the compiled Wilson project root, set both absolute paths and run

~~~sh
study=/absolute/path/to/who-changed-the-answer
reviews=/absolute/path/to/peer-review/yang-mills
lake env python3 -B "$study/replay.py" --project "$PWD" --reviews "$reviews"
~~~

In a full repository checkout omit `--reviews` to use the directory above the study. The runner pins four predecessor manifests by SHA-256, checks the files they list, and verifies the All at Once inventory, release inputs and 134 earlier client sources. By default it rebuilds those earlier clients first. Add `--prepared` with those compiled clients on `LEAN_PATH` to trust their existing objects after the source checks.

Both modes rebuild the 52 immediate predecessor modules and the nine modules in this study’s Wilson chain in a fresh temporary directory, including leanchecker replay. Expect 176 predecessor reports and 25 current reports. The [captured Wilson log](replay.txt) records the original run using prepared upstream objects, including the immediate predecessors. Its final count of 18 excludes the seven overlapping reports. The public runner shows both counts.
