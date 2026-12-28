# How to replay Review 20

[Overview](README.md) · [Derivation](proof.md) · [Source pages](printing.md) · [Restarts](restarts.md)

## No installation for the two systems

Play [Off with which row?](https://grativy6.github.io/peer-review/off-with-which-row/explore.html) online or unpack the [ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/off-with-which-row.zip) and open `explore.html` in a browser. The four-variable demonstration works offline and implements integer condensation with explicit checks before division. First drop the bottom equation in both systems. Undo the failed move, reveal the bit and use the separate controls. The exact answer is $(1,1,2,3)$.

## Finite replay

From a fresh unpacking, with Python 3.11 or later and assertions enabled, run

```sh
python3 -B verify.py
```

This verifies the release files and runs [check.py](check.py). To keep the table, run `python3 -B check.py new-results.json` with a new filename. A Git checkout that rewrites line endings can change file hashes. Use original ZIP bytes for the digest comparison.

| Control | Tested domain and outcome |
|---|---|
| Printed arithmetic | Pages 151–155. The determinants −8 and 36 and both solutions reproduce. See [the two print issues](printing.md). |
| Two families | Both positive integer systems for each size 4 through 10. All 2,032 complete endpoint strings classified. Exactly one quarter work for each input. |
| Independent comparison | Every interval, including unreachable ones, was checked for each family. Integer condensation is compared with rational elimination with row pivoting. The terminal identity and prefix substitutions are checked separately. |
| Signs | 512 three-by-three patterns. All 14,400 pairs of permutations on one five-by-five input fail. A single row addition succeeds. |
| Rotation | 8,990 window counts for sizes 2 through 30. The seven-row witness gives 8112 and requires two fresh order-three rows relative to the starting table. |

The finite controls use CPython’s standard library. They do not estimate failure probabilities for a random population of matrices.

## Lean replay

Use [Lean 4.32.1](lean-toolchain) and a prepared [Mathlib checkout at 520045ab](https://github.com/leanprover-community/mathlib4/tree/520045ab14e26149ee970e2e617ca04b09bde5d6). No project-specific library is required. From the unpacked review directory, on a machine with Git, Python, elan and Lake, one way to set up an isolated checkout is

```sh
review="$PWD"
git clone --branch v4.32.1 --depth=1 https://github.com/leanprover-community/mathlib4.git ../mathlib-review20
cd ../mathlib-review20
test "$(git rev-parse HEAD)" = 520045ab14e26149ee970e2e617ca04b09bde5d6 || exit 1
lake exe cache get
lake env python3 -B "$review/verify.py" --lean
```

Use a fresh path for that example. If the matching build is already available, reuse it with the last command. The runner places the four compiled files in a temporary directory. It checks printed axiom reports and invokes the bundled `leanchecker` for each module. No network access is needed for replay once dependencies are available.

| File | Reports | What is checked |
|---|---:|---|
| [Endpoints.lean](Endpoints.lean) | 6 | Endpoint choice from actual field matrices, inheritance of interior conditions even with an arbitrary replacement constant column, and safety after changing ends |
| [Count.lean](Count.lean) | 2 | The specific zero-test decision and injection of arbitrary tails into winning schedules |
| [Twins.lean](Twins.lean) | 8 | The rational four-variable tables, all interior divisors, final pair, exact winning paths, impossibility from the shared receipt and one-bit recovery |
| [Signs.lean](Signs.lean) | 4 | Two printed arithmetic checks, all local sign patterns and the obstruction to any reindexing at order at least five |

The 20 reports use only subsets of the ordinary axioms `Classical.choice`, `propext` and `Quot.sound`. The files contain no postulated condensation identity. The general pivot proof works directly from determinants using the adjugate. The full connection to the paper, the positive example family in all sizes and the counting formula for reused windows are hand arguments. No theorem certifies a historical transcription, the web interface, or the reliability of a numerical implementation.

