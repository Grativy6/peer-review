# Eight papers, eight checks

**What can you recover from the measurements a proof keeps?**

[Try the eight experiments](https://grativy6.github.io/peer-review/eight-papers/family/explore.html) · [Read the referee report](report.md) · [Sources and replay](VERIFY.md)

In one example, four functions have a product with a zero of order four. How many of the functions have simple zeros?

It could be **all four**. It could also be **none**. Even after imposing conjugate symmetry, all three lists below fit.

| First | Second | Third | Fourth | Total |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 2 | 2 | 0 | 4 |
| 1 | 1 | 1 | 1 | 4 |
| 2 | 0 | 0 | 2 | 4 |

[Paper 8 raises exactly this problem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L239-L270). The extra input is a theorem about individual representations. The cyclic action on five coordinates with sum zero gives one copy of each nontrivial character. **Given that theorem**, the middle row follows. Later the authors calculate the four derivatives. We rebuilt the finite system behind that calculation, starting with the printed relations.

## What we checked

OpenAI’s [December 25 release](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/history.md#december-25-2026) groups eight manuscripts around the Birch and Swinnerton-Dyer conjecture. Its central claim relates the order of vanishing of an analytic function to the rank of a group of rational points and specifies the first nonzero coefficient. The [repository](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/README.md) attributes the work to an unnamed internal model.

We read selected arguments in **all eight manuscripts**, in release order. Across 2,478 PDF pages we also checked the targets of explicit inter-paper links and a defined class of numbered citations. This is a partial technical review. **We found no refutation in those checks. The claimed proof of BSD remains unverified by this review.**

| # | Paper | Test | What survived |
| --- | --- | --- | --- |
| 1 | [Artin holomorphy](report.md#1-the-cost-of-recurrence) | Recurrence with a growing list | The amplitude cost grows linearly. Quadratic rescaling removes it. |
| 2 | [Construction and Riemann–Roch](report.md#2-infinite-sampling) | Recovering zeros from samples | The schedule separates frequencies in the limit. A finite experiment can come arbitrarily close to a collision. |
| 3 | [Comparison to Galois cohomology](report.md#3-the-first-flat-step) | A spanning certificate | One flat step is conclusive given the length identity. A finite stretch of growth can be ambiguous. |
| 4 | [Periods, heights and regulators](report.md#4-the-possible-singularity) | Extending a central value | Measure-valued curvature limits the possible singularity to one logarithm. |
| 5 | [Strong BSD over ℚ](report.md#5-the-spacing-of-the-samples) | Sampling on a real ray | A full progression supplies a divergent sum. Powers of two can miss a central value. |
| 6 | [L-functions of abelian varieties](report.md#6-moving-disks) | A moving disk | The lower bound is exponential. Ordinary exponential decay alone can leave a discrepancy. |
| 7 | [BSD over number fields](report.md#7-the-missing-phase) | From modulus to positive value | The zero-free right half-plane and positivity supply the phase, conditional on the cited cancellation theorem. |
| 8 | [Artin twists](report.md#8-the-four-derivatives) | Four simple zeros and their derivatives | The product alone permits three allocations. The symbol calculation reproduces the printed numbers. |

## Three results you can replay

* **The 194 symbols.** [Exact elimination](symbols.py) leaves 32 free columns. A 31-by-31 determinant is 11,600. A second elimination reverses the order of the constraints and gives the same solution after scaling. The weighted cusp sums are $(-4,0,4,-8,8)$.
* **Two waves, 100 readings.** A frequency gap of 18,457,556,052 leaves a phase difference below one millionth of a turn at each of the first 100 sample times in Paper 2. Two distinct positive times on that schedule still separate individual frequencies if measured exactly. [Lean proof](Sampling.lean).
* **A missing central value.** Our analytic example agrees with zero at every positive power of two and differs at the center. It keeps several strong regularity properties used in Papers 4–6. Paper 5 actually samples a full arithmetic progression. [Why the distinction matters](report.md#5-the-spacing-of-the-samples).

The most useful next check is the **uniform cancellation estimate** in [Paper 7, Proposition 1.4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L780-L815). We verified how the estimate is used. Establishing the estimate itself, across the stated class of representations and moving tests, remains a separate obligation.

*Chris Pang with Hearthline (OpenAI Codex). AI-assisted, sequential self-review of public manuscripts. No access to the originating model or its private records.*
