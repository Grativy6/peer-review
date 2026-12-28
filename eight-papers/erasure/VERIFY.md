# Checking the erasure experiment

[Puzzle](README.md) · [Mathematical argument](PROOFS.md) · [Control panel](https://grativy6.github.io/peer-review/eight-papers/erasure/explore.html)

## Scope and sources

* OpenAI, [*The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields*](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2458-L2513), December 25, 2026 edition at `0364b3e06d1c3b91010358658966a9ae79491f15`. We checked the transition from the joint-kernel bound to Lemma 5.2(2) and the use of erasure in [Lemma 8.3](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5111-L5217). We did not independently verify the arithmetic category, its common realization or the full BSD claim.
* Christopher D. Pang, [APCI Lean Audit](https://github.com/Grativy6/PAL-Lean-Audit/tree/421a01dff3bc001271205942cf6a140dfdc8bdce/projects/APCI), APCI-LEAN-AR0001. APC-T01 gives factorization on the reachable image. APC-T03 transports a collision through post-processing. The [interface](https://github.com/Grativy6/PAL-Lean-Audit/blob/421a01dff3bc001271205942cf6a140dfdc8bdce/projects/APCI/APCILeanAudit/Interface.lean) is an external input. This work does not revise the audit.
* Our comparison model, the question-specific residual and the half-cut constants are reviewer analyses. No priority claim or independent human review is implied. Sources checked December 27, 2026.

## Arithmetic replay

Open the [experiment](https://grativy6.github.io/peer-review/eight-papers/erasure/explore.html) in your browser. To check the finite cases, use Python 3 with its standard library in this directory.

~~~sh
python3 -B check.py
~~~

[check.py](check.py) uses exact integer arithmetic modulo eleven and rational costs. It compares direct evaluation of all $11^4$ inputs against elimination for all 256 subsets. It checks every fiber size, the answer count for each of eight edges on the zero fiber and the repair identities on every input. Translation between fibers is justified in [Residual.lean](Residual.lean). The scalar check sorts all 6,561 choices of four weights from 1 through 3 and four ratios from 0 through 2, normalizing each set of weights to total two.

| Retained edges | Rank distribution, counted by subsets |
| ---: | --- |
| 0, 1, 2, 3 | Full row rank for all 1, 8, 28, 56 subsets respectively |
| 4 | Rank three in 17, rank four in 53 |
| 5 | Rank three in 6, rank four in 50 |
| 6 | Rank three in 1, rank four in 27 |
| 7, 8 | Full source rank for all 8 and 1 subsets respectively |

The browser control checks covered all 256 subsets and eleven questions at desktop width. They compared the displayed rank, ambiguity and minimum repair size against separately computed row ranks and an exhaustive search of supersets. All 805 ambiguous settings produced an actual collision. Three narrower widths received additional checks. The finite run tests this model only.

## Lean replay

Use Lean 4.33.1 and a prebuilt [Mathlib checkout at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From that project’s root run

~~~sh
lake env python3 -B /absolute/path/to/erasure/replay.py
~~~

This builds the seven independent local modules and [twelve importing examples](Check.lean). For the additional APCI client, save [the exact original source](https://raw.githubusercontent.com/Grativy6/PAL-Lean-Audit/421a01dff3bc001271205942cf6a140dfdc8bdce/projects/APCI/APCILeanAudit/Interface.lean) unchanged, then append `--apci /absolute/path/to/Interface.lean`. The runner checks SHA-256 `94a81ed49c32457bf40404200f8632edee1bee1784080efbaa0ae02c244f7ab4`. The original separate audit used Lean 4.32.1. Our integration builds the unchanged source in a temporary Lean 4.33.1 directory.

Append `--second /absolute/path/to/lean4lean` for a matching second checker. [replay.py](replay.py) checks named axiom reports and kernel module coverage and installs nothing. With the APCI integration, our clean run replayed eight local modules. Lean4Lean at `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3` checked 126 declarations. The 45 named reports used only subsets of `propext`, `Classical.choice` and `Quot.sound`.

| Modules | Checked statements |
| --- | --- |
| [Coimage](Coimage.lean) | Abstract factorization, kernel criterion, monicity, post-processing |
| [Residual](Residual.lean) | Vector fibers, rank increment and optimal linear supplement |
| [Deficit](Deficit.lean) | Clipped rank differences, error propagation and aggregation |
| [Panels](Panels.lean) | All-subset rank bound, blind rank and repair for the general linear family |
| [EightEdges](EightEdges.lean), [Exceptions](Exceptions.lean) | The eleven-value collision, interpolation repair and two mixed exceptions |
| [HalfCut](HalfCut.lean) | Median and recentering identities, scalar local and global inequalities |
| [APCIClient](APCIClient.lean) | Application of the pinned APCI interface to linear readings and concrete witnesses |

The argument relating lengths to stacked image increments in the general abelian setting is on paper. The formal increment theorem uses vector spaces. The sharp examples for the constants are scalar constructions. The proof that a particular arithmetic graph satisfies the numerical hypotheses remains external.
