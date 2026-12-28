# One row for a moving test

**A closer check of [Paper 7, Proposition 1.4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L780-L805) in OpenAI’s December 25, 2026 BSD series.**

[Try the tradeoff](https://grativy6.github.io/peer-review/eight-papers/trace-window/explore.html) · [Argument and audit](PROOFS.md) · [Verification record](VERIFY.md) · [Lean client](Check.lean)

The test changes every time the window moves. Can the same estimate still work? **Yes, conditional on the paper’s digit-allocation lemma.** The proof fixes the derivative budget before choosing the test. We found a way to keep the graph small even as that budget grows. This review does not verify the arithmetic construction of the graph or certify BSD.

## Why the order of the choices matters

To sum an Euler logarithm, [the paper uses](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L360-L392) a test depending on both a window index and a complex parameter. A bound with an uncontrolled constant for each new test would be insufficient. Proposition 1.4 supplies a common constant and a finite number of derivatives for all tests supported in a fixed interval.

The graph compares two ways of reading a hidden word. Its near version must detect an energy change. A strong enough response would force that same change to disappear in the far version. The contradiction limits the prime sum.

## A smaller graph

The paper normalizes the largest Taylor coefficient. Our variation first searches a short interval for a large **derivative of the translated sum**. We penalize higher derivatives. The maximum gives a test with a large constant term and controlled nearby derivatives. A single polynomial row now suffices with its pivot always at degree zero.

Here is a concrete budget. The coefficient field is rational, the local growth exponent is $1/2$, the translation rank is bounded by four and the requested exponent allowance is $0.01$. The goal is a weighted prime sum of size $O(X^{0.01})$ on a normalized test class.

| Sufficient route | Polynomial degree budget | Source sides at rank 4 | Test derivative order |
| --- | ---: | ---: | ---: |
| Smallest integer meeting the paper’s stated $k\eta>3$ prescription | 750 | 756 | 751 |
| Our selection, keeping the printed precision | 4 | 9 | 617 |
| Our selection, using the endpoint tolerance | 2 | 7 | 370 |
| Same tolerance, spending more sides | 16 | 21 | 155 |

The first row uses the paper’s graph parameter $k=751$, with $k+1$ appended coordinates, even though its Taylor expansion stops at degree $k-1$. Our rows separate polynomial degree from the number of derivatives searched. The first two rows use [Lemma 4.5](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2233-L2248) as stated. The last two use the **reviewer’s one-word relaxation**, which needs its endpoint proof.

These counts compare particular sufficient arguments. [Theorem 2.3](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L905-L926) uses the later frequency-band analysis. At scale parameter zero in this example it already gives an estimate with two derivatives in an $L^2$ norm. Our aim here is a smaller fixed-window proof to inspect. We make no claim of a better cancellation rate or a cheaper computation.

## Why one digit matters

Put a hidden integer $m$ between 0 and 255. A coefficient error $1/256$ moves $m$ by less than one rounding unit. In contrast, with error $1/16$, the shift $\lfloor m/16\rfloor$ takes 16 equally frequent values. That costs four bits of extra information when the original reading is fixed. [Open the grid](https://grativy6.github.io/peer-review/eight-papers/trace-window/explore.html) and move the error slider.

The [paper’s endpoint lemma](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5332-L5367) permits a bounded displacement in units of its grid. That is why a response error of order $1/Q$ can suffice instead of the printed $1/Q^2$ for one rational word of size $Q$. The larger tolerance is enough for a quadratic. A simple smooth response shows why a straight line can fail in this approximation scheme.

## What remains open in our review

The [final Lean theorem](Window.lean) carries the graph hypothesis explicitly. It handles real finite translated sums and a uniform test bound at the displayed exponent. The missing bridge to actual prime sums is the **existence of the near and far systems with the required estimates**. In particular, the rank lower bound after arbitrary erasures in [Lemma 5.2(2)](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2488-L2505) must work for the same systems used by the energy argument. [See the dependency ledger](PROOFS.md#where-verification-stops).

*Chris Pang with Hearthline (OpenAI Codex). AI-assisted self-review. Parameter choices and the smaller constructions are our analysis. No priority claim.*
