# What was checked

[Study](README.md) · [Proof map](MAP.md) · [Recorded reports](replay.txt) · [Audit](AUDIT.md)

The recorded run compiled all ten modules in a fresh directory against prepared dependencies. The first eleven reports belong to Room B’s OneDirection.lean. The next 39 cover nine modules from APCI. The combined run used Lean 4.36.0 and leanchecker. A report lists assumptions of the named Lean declaration. The [two-bell construction](TwoBells.md) is a hand argument. No uniform positive response for the selected Yang–Mills winners is claimed.

## Replay

Use Python 3.11 or later. The [runner](replay.py) checks the extracted packet with no Lean installation or network access when invoked with `--check-only`.

~~~sh
python3 -B replay.py --check-only
~~~

For proof replay use a checkout of [the earlier clients at 9186c13](https://github.com/Grativy6/peer-review/tree/9186c132cbd5945b0f3e5dcc059d049a46eb5cfc/yang-mills), the compiled [Wilson release v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), Lean 4.36.0 with leanchecker, and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. See the [All at Once setup](https://github.com/Grativy6/peer-review/blob/9186c132cbd5945b0f3e5dcc059d049a46eb5cfc/yang-mills/all-at-once/VERIFY.md#reproduction) for the release build and Mathlib imports. Keep the original file bytes, including line endings.

From the compiled Wilson project root, set the two absolute paths and run

~~~sh
study=/absolute/path/to/what-the-switches-can-hear
reviews=/absolute/path/to/peer-review/yang-mills
lake env python3 -B "$study/replay.py" --project "$PWD" --reviews "$reviews"
~~~

In a full repository checkout omit `--reviews` to use the folder above the study. The runner checks release inputs and 134 earlier client sources against the pinned All at Once inventory, then rebuilds and replays the earlier clients and the ten packet modules in a fresh temporary directory. It expects 11 Room B and 39 follow-up reports, each using only a subset of propext, Classical.choice and Quot.sound.

For a shorter run, put the already compiled earlier client directories on `LEAN_PATH` alongside the project dependencies and add `--prepared`. This still checks the earlier source hashes but trusts the provided objects. It does not authenticate their correspondence to those sources. All ten packet modules are freshly compiled and replayed in either mode.
