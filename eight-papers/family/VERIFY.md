# Scope and reproduction

[Overview](README.md) · [Report](report.md) · [Interactive controls](https://grativy6.github.io/peer-review/eight-papers/family/explore.html) · [Pinned files](sources.json)

## Eight sources

OpenAI, December 25, 2026 editions in [Family 387](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/history.md#december-25-2026). Checked December 27. The eight main TeX files and eight PDFs were verified against Git blob IDs on revision `0364b3e06d1c3b91010358658966a9ae79491f15`. Numbers here follow release order. The second through fourth and sixth papers are the four parts of *Synthetic arithmetic cohomology*.

| # | Manuscript | PDF pages | Source lines | Proof openings | Linked | Typed |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 1 | [Artin holomorphy and positive interpolation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf) | 34 | 2840 | 15 | 7 | 9 |
| 2 | [Synthetic arithmetic cohomology I. Construction and Riemann–Roch](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf) | 441 | 37905 | 206 | 2 | 15 |
| 3 | [Synthetic arithmetic cohomology II. Comparison to Galois cohomology](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf) | 546 | 45983 | 336 | 15 | 313 |
| 4 | [Synthetic arithmetic cohomology III. Periods, heights and regulators](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf) | 641 | 54150 | 353 | 27 | 855 |
| 5 | [The strong Birch and Swinnerton-Dyer conjecture for elliptic curves over ℚ](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf) | 192 | 16442 | 85 | 25 | 400 |
| 6 | [Synthetic arithmetic cohomology IV. L-functions of abelian varieties](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf) | 315 | 27104 | 158 | 51 | 949 |
| 7 | [The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf) | 99 | 8790 | 43 | 23 | 70 |
| 8 | [Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/paper.pdf) | 210 | 18051 | 116 | 13 | 258 |
| | **Total** | **2478** | **211265** | **1312** | **163** | **2869** |

**Linked** counts explicit two-argument cross-paper destination macros. They point to 101 distinct named targets in the published PDFs. **Typed** counts recognizable result type and number pairs in bracketed citations to the eight papers. A link can also be a typed citation. The counts overlap. The parser checks the first type-number pair for each explicit type word and skips untyped continuations. It also checks selected literal internal reference commands against labels. It cannot detect a semantically wrong reference to an existing result of the correct type.

For a read-only audit supply a checkout at the pinned revision containing just the listed manuscript folders or the whole upstream repository. The script needs Python and `pypdf`, tested with version 6.10.0.

~~~sh
python3 -B audit.py /path/to/openai-math
~~~

Optionally append `--links references.tsv` for a new local table. The audit checks file identities before scanning. The lexical numbering accounts for the section reset and theorem counter adjustment in [Paper 7](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L290-L302). We compared the resulting 2,493 statement numbers with PDF destinations. This count includes definitions and examples. No TeX compilation is required.

For local indexing only, two TeX font-map includes per file were commented in disposable copies without changing line numbers. The report and the replay use the originals. The index is a navigation aid. We did not read all 211,265 lines end to end, check every external theorem or independently reconstruct the synthetic cohomology. The named passages in the report identify the actual mathematical coverage.

## The separate correction

The [December 25 note](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/README.md#correction-december-25-2026) refers to Proposition 18.3 of an earlier finiteness manuscript, outside the eight. We verified the [updated source](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L40447-L40456) at blob `b0c0cd90f6a5ee366cd983c100a212f8a868ac50`. In that section $S=e_9$, High is $e_{50}$ and $e_j=\exp((\log d)^j)$. The [station mesh](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L40172-L40197) uses a denominator comparable to $e_{0.48}$. Its slot count $O(B_0^4\log B_0)$ fits a fixed power of $S$. The [generator construction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L39735-L39772) uses the much larger $e_{18}$ grid. A bound by a fixed power of $e_{18}$ alone does not imply a fixed power of $S$.

Taking logs gives $O((\log d)^{18})$, below every positive fixed power of $d$ asymptotically. Likewise a fixed power of High contributes $O((\log d)^{50})$ to the logarithm of the arity. Multiplying a Mid depth by such a subpower factor retains the Mid exponent with an $o(1)$ allowance. This validates the growth-rate distinction, given the asserted size bounds. It does not reverify the construction of the generators or the finiteness theorem. [Paper 3’s use of finiteness](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L30485-L30533) is one place where the difference matters.

## Exact replay

From this review directory, run the standalone arithmetic check. Python’s standard library suffices. The script uses integer and rational arithmetic throughout.

~~~sh
python3 -B symbols.py
~~~

The 390 projective labels, both relations at each, 194 Hecke rows and both continued-fraction conventions are explicit in [symbols.py](symbols.py). Expect rank 162, 32 free symbols, determinant 11600, an integral normalized solution, the two cusp rows and determinant 40. The program checks the combined rank in a different order and evaluates the fifth-root polynomial identity by reduction. Archimedean and arithmetic inputs to the derivative formula remain separate.

## Lean replay

Use a prebuilt [Mathlib checkout at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1. From that project’s root run

~~~sh
lake env python3 -B /absolute/path/to/eight-papers/replay.py
~~~

Append `--second /absolute/path/to/lean4lean` to include a matching second verifier. [The runner](replay.py) builds in a temporary directory with warnings as errors, checks 20 named axiom reports and replays all four modules using `leanchecker`. The [client](Check.lean) imports the results in ten examples. Our Lean4Lean run, revision `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3`, checked 65 declarations. The named dependency lists used only subsets of `propext`, `Classical.choice` and `Quot.sound`.

| Source | Formal scope |
| --- | --- |
| [Sampling](Sampling.lean) | Paper 2. Irrational coefficient alternative, phase separation and close samples |
| [Plateau](Plateau.lean) | Paper 3. The finite exponent model, termination and finite-prefix obstruction |
| [Estimates](Estimates.lean) | Papers 1, 4, 5, 6, 7. Five scalar steps with their hypotheses explicit |
| [Quintic](Quintic.lean) | Paper 8. Order alternatives, polynomial factor, magnitude ratio and two linear equations |

These are companion checks authored for this review. No upstream formal proof is inferred. The full bounded analytic example in the report is proved on paper.

## Offline walkthrough

Open [the experiment](https://grativy6.github.io/peer-review/eight-papers/family/explore.html). Source links need the internet. The eight controls use rounded browser arithmetic for illustrations. The phase display uses a stable reciprocal instead of subtracting large, nearly equal floating-point numbers. Offline browser checks exercised all 498 control positions at each of four widths, navigation, keyboard input, source locations and selected arithmetic invariants. The display supplies no proof by numerical approximation.
