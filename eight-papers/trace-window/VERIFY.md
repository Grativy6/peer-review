# Evidence and replay

[One row](README.md) · [Mathematical argument](PROOFS.md) · [Experiment](https://grativy6.github.io/peer-review/eight-papers/trace-window/explore.html)

## Scope

Checked 27 December 2026. This is a focused follow-up to Review 13, a sequential AI-assisted self-review. The primary source is OpenAI, *The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields*, December 25 edition. The GitHub revision was [0364b3e](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15). The source was unchanged when revisited. All line links in the argument use that revision.

| Evidence | Locator | Result and boundary |
| --- | --- | --- |
| [Proposition 1.4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L780-L835) and [the reduction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2322-L2379) | Paper 7, blob `4f3fe301e3ea1b321aff947c9361c4feff58fe99` | The uniform scalar deduction checks out conditional on Lemma 4.5. |
| [Definition 4.4 and Lemma 4.5](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2210-L2256) | Paper 7, lines 2210–2256 | The printed response requires order $Q^{-2}$. The derivative selection with this tolerance is a conditional consequence. |
| [Endpoint](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5332-L5391) and [last transport](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5542-L5590) | Paper 7, section 8 | Reviewer’s proposed $Q^{-1}$ tolerance applies to one full rational word. It uses the original endpoint and comparison lemmas and changes the last error requirement. |
| [Construction and Riemann–Roch](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L14312-L14333) | Paper 2, blob `baa17b301af694e34f6e3032f66b90453b97f398` | Checked selected statements on common restrictions, rank and local contact against their uses. The foundational constructions were not independently reproduced. |

The review traced Paper 7 sections 4–8 through the allocation argument, with selected checks in Paper 2 including [31.4–31.5](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L19268-L19420), [32.3](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L19724-L19740) and [32.17–32.20](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L21437-L21800). It leaves the validity of the imported geometric and score machinery open. No priority claim is made. The stronger [Theorem 2.3](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L905-L927) and its frequency-band argument are outside the proof we give.

## Exact controls

Run `python3 -B check.py` from this directory. No packages are needed. [The program](check.py) uses fractions and integers.

* For each allowance $s/100$, $1\le s\le25$, each degree from 1 to 39 and both precision powers, test feasibility. Of 1,950 cases, 1,850 have explicit interior parameter choices and 100 are excluded. The two smallest degree budgets at $s=1$ also have Lean proofs.
* For words of one to twelve bits use each power-of-two divisor of the word count. Direct evaluation checks 98,304 word cases. For the affine barrier and quadratic remainder the program checks 2,056 rational inputs. The full real inequalities are in Lean.
* Open [the experiment](https://grativy6.github.io/peer-review/eight-papers/trace-window/explore.html). At each of four widths, offline browser tests replayed every budget and all nine rounding settings. The controls count derivatives and source sides. A graph side can contain many vertices.

## Formal checks

Use Lean 4.33.1 and the built [Mathlib revision 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From that project’s root run

~~~sh
lake env python3 -B /absolute/path/to/trace-window/replay.py
~~~

An optional `--second /absolute/path/to/lean4lean` runs a matching second checker. The [runner](replay.py) compiles in a temporary directory, rejects diagnostics, compares the exact dependency report names and asks `leanchecker` to replay the ten modules. The [importing client](Check.lean) uses the results in twelve examples.

| Files | Checked content |
| --- | --- |
| [Select](Select.lean) | Weighted maximum over increasingly wide compact intervals |
| [LocalTaylor](LocalTaylor.lean), [Quadratic](Quadratic.lean), [Uniform](Uniform.lean) | Real Taylor and log bounds, normalization and uniform quadratic row |
| [Transfer](Transfer.lean), [Budget](Budget.lean) | Logarithmic absorption, exponent inequalities and 370 versus 617 |
| [Endpoint](Endpoint.lean), [Barrier](Barrier.lean) | Rounding, equal-size fibers, affine obstruction and quadratic control |
| [Bridge](Bridge.lean), [Window](Window.lean) | Integral energy comparison and conditional finite-sum bound |

The clean local run produced 30 named axiom reports using only subsets of `propext`, `Classical.choice` and `Quot.sound`. Lean4Lean revision `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3` checked 97 declarations. The endpoint modification inside the categorical proof and the general higher-degree Taylor argument are on paper. The client’s final conclusion is conditional on `GraphInput`. No upstream Lean result is claimed.
