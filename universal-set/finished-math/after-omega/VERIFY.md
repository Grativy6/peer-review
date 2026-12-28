# Replaying Form 17ω

[The argument](README.md) · [Theorem index](MAP.md) · [Runner](replay.py) · [Small finite tests](check.py)

[Play in your browser](https://grativy6.github.io/peer-review/universal-set/finished-math/after-omega/explore.html) or open `explore.html` from the [offline packet](https://github.com/Grativy6/peer-review/raw/refs/heads/main/universal-set/finished-math/after-omega.zip). The examples illustrate the model with explicit continuations. No browser animation or finite run represents a completed infinite computation.

## Dependencies

The replay uses two unchanged earlier studies. Keep [FinishedMath.lean](../FinishedMath.lean) one folder above this file. Keep the six Lean modules of [A Receipt for the Receipt](https://github.com/Grativy6/peer-review/tree/9a1b871a8b57b91e29f55eaba7008d6de39d9e53/universal-set/finished-math/receipt-for-the-receipt) in the sibling folder `receipt-for-the-receipt`. The local ZIP includes the seven sources, whose digests are checked by the runner.

Select Lean 4.34.1 with the [prepared Mathlib release](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Set STUDY to the absolute path of this after-omega directory. From that Mathlib checkout use

~~~sh
lake env python3 -B "$STUDY/replay.py"
python3 -B "$STUDY/check.py"
~~~

With that release and absolute compiled package paths already on LEAN_PATH, run `python3 -B replay.py` and `python3 -B check.py` in this directory. That is how the checks ran on Dust. The runner creates fresh temporary outputs. No network request or installation is needed once the dependencies are available.

## Results

28 December 2026 · Python 3.12.3, Ubuntu 24.04, Lean 4.34.1, `--trust=0`, warnings treated as errors. The seven dependency files and seven follow-up files compiled. The runner compared the reported names with the requested names, checked 46 parent reports and 50 new reports, and allowed only subsets of `propext`, `Classical.choice` and `Quot.sound`. These are standard Lean kernel checks. No second kernel or independent research replication is claimed.

The finite controls enumerate every pair of binary strings of equal widths 1 through 6, with a specified zero tail. All 5,460 instances had the predicted earliest second-block observation length. The reverse lookup enumerated 2, 4, 16, 256 and 65,536 distinct tables for address widths 0 through 4. The 17-bit result is proved by Lean without enumerating its tables. The parity control checks matching prefixes of lengths 0 through 127.

Browser checks covered the first-zero parity switch and the missing visitor, changing a hidden drawer, opening it, defeating the revised deadline, the all-zero convention and changing the reverse address from width 17 to zero. The all-zero case is declared by the input specification. No finite preview can verify it.
