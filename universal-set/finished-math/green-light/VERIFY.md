# What the Department asked Lean to sign

[Play](https://grativy6.github.io/peer-review/universal-set/finished-math/green-light/explore.html) · [Explanation](README.md) · [Captured output](replay.txt) · [Download](https://github.com/Grativy6/peer-review/raw/refs/heads/main/universal-set/finished-math/green-light.zip)

## Change only the claim

The proof term in both tests is `continuum_limits_are_resolved False 17`. The first request succeeds. The second triggers the expected type mismatch.

~~~lean
Tendsto (fun n => lamp (reading False 17 n)) atTop (𝓝 1)
FloorOften (reading False 17)
~~~

The mismatch alone does not prove a statement false. [The appeal theorem](GreenLight.lean#L68) proves that the second claim is equivalent to False. Lean also proves that the raw numbers on this branch tend to zero.

## Two mathematical descriptions

| Question | Lean | Rocq |
| --- | --- | --- |
| Same initial payments? | Real equality through the cutoff | Pair (1, 1) through the cutoff |
| Always green? | Every payment is positive | Both entries of every fraction are positive |
| One fixed amount reached arbitrarily late? | Some real d > 0 recurs as a lower bound | For some integer k ≥ 1, the denominator is at most k times the numerator arbitrarily late |

Match the Boolean to the truth value of the proposition. Every positive real dominates a positive reciprocal integer. That translation was checked by hand. Each kernel checks its own formal statement. Rocq does not formalize the real limit or the repair.

## Replay

The page works offline. Open the HTML file from the extracted folder. For the [arithmetic comparison](check.py) use Python 3.12 and Node 24. The Python reader sums powers of two and uses exact fractions. The JavaScript reader shifts a big integer. They agree on 11,834 inputs including all 61 cutoff settings at the repair row. This is a finite control.

For [proof replay](replay.py) use Lean 4.36.0 with leanchecker, [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Rocq 9.3.1 with Stdlib and rocqchk. From the extracted folder in a Linux environment with the compilers on PATH and the built Mathlib dependencies on LEAN_PATH, run

~~~sh
sha256sum -c SHA256SUMS
python3 -B check.py
python3 -B replay.py
~~~

Alternatively run `lake env python3 -B /absolute/path/to/green-light/replay.py` from the prepared Mathlib project with the Rocq tools available. The recorded test used installed dependencies. It did not test a fresh toolchain installation.

Ten Lean reports use only propext, Classical.choice and Quot.sound. All three printed Rocq results are closed under the global context. [The log](replay.txt) includes the deliberate error. The runner checks that the original type succeeds and that the different type fails for the expected reason.
