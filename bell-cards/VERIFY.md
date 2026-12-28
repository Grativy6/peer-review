# Sources and replay

[Puzzle](README.md) · [Mathematics](proof.md) · [Referee report](report.md)

## Reproduce the example

Open [the experiment](https://grativy6.github.io/peer-review/bell-cards/explore.html) with JavaScript enabled. **Next deck** changes the hidden card counts. **Reveal Bob’s count** shows his individual result and the complete multiset. Try 16, then 32.

From this directory run the independent arithmetic implementation with Python 3.10 or newer. It uses the standard library.

~~~sh
python3 -B check.py
~~~

[check.py](check.py) forms all 64 assignments directly. It computes six signed four-term tests per assignment. Their sum ranges from −12 to 12. Exactly eight assignments score 12, with the next score 8. Grouping by nine products gives four pairs. Rational elimination recovers their masses from the forced table and normalization. The program tries every integer split of these totals for sizes 1–64, rejecting nonintegral totals before enumeration. It compares the reconstructed rows with the formula only after checking Alice’s counts and recomputing Bob’s.

| Size | Splits tried | Alice balanced | Possible Bob counts |
| ---: | ---: | ---: | --- |
| 16 | 432 | 2 | 7, 9 |
| 32 | 3,993 | 3 | 14, 16, 18 |
| 48 | 16,384 | 4 | 21, 23, 25, 27 |
| 64 | 46,305 | 5 | 28, 30, 32, 34, 36 |

Total 67,114 splits. Every other positive size below 65 has a nonintegral constant-pair total. This enumeration uses the equality reduction from [the proof](proof.md). It is a second implementation by the same reviewer, not independent experimental evidence.

## Reproduce the Lean results

Use **Lean 4.34.1** with [Mathlib v4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). In a project with the compiled dependencies available, run the following. Replace the final argument with the absolute path of this directory’s replay script.

~~~sh
lake env python3 -B /path/to/bell-cards/replay.py
~~~

If the toolchain is on PATH and LEAN_PATH already contains the compiled dependencies, the direct form tested here is

~~~sh
python3 -B replay.py
~~~

The [runner](replay.py) creates a fresh temporary output directory, compiles all seven modules with implicit variables disabled and warnings treated as errors, and requires 21 axiom reports. It makes no downloads. Supply the specified Mathlib build. The version check covers Lean itself.

| Module | What it checks |
| --- | --- |
| [Page199.lean](Page199.lean) | Four bounded local responses with integrable products on a common probability space, equation (22), the geometric ceiling, numerical implications for the three- and four-direction tests. |
| [Bell.lean](Bell.lean) | All 64 deterministic cards, arbitrary nonnegative real weights of total one, the error floor, the mass outside the winning set and support at equality. |
| [Rigidity.lean](Rigidity.lean) | Every optimal entry, four pair totals and an attaining balanced distribution. |
| [Deck.lean](Deck.lean) | Uniqueness with both observers balanced, an unbalanced alternative and the divisibility-by-32 criterion. |
| [Reveal.lean](Reveal.lean) | The full one-parameter family with Alice balanced, and reconstruction from one Bob mean. |
| [Counts.lean](Counts.lean) | Necessary sizes and counts, and explicit decks for every permitted pair of integers. |
| [Check.lean](Check.lean) | Identical receipt, failure of every deterministic count reader at size 16, one-bit repair and axiom inventory. |

The clean run used Python 3.12.3 on Linux and the existing compiled Mathlib cache. Each reported dependency list was exactly `propext`, `Classical.choice`, `Quot.sound`. No second kernel ran. The interface was checked in a browser for all 14 displayed decks, hidden and revealed states and reset.

**Boundary of the formalization.** The angular choices, physical interpretation, conversion from a bounded factor model to a probability law on deterministic assignments, and the binary encoding cost are explained on paper. The integral argument and the discrete inverse results are separate Lean developments. The Python check does not test a laboratory or infer hidden outcomes from a sample.

## Source record

* J. S. Bell, [*On the Einstein Podolsky Rosen paradox*](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195), Physics **1**, 195–200 (1964). [Six-page scan](https://quantum.country/assets4/Bell1964.pdf). Inspected the printed formulas visually, especially (6), (9), (15) and (19)–(22). Examined copy SHA-256 `05e2a8d5c70a4da9dbb7497049e8046bf58488aa0c498875283a0f68c37d6b2b`. No source PDF is included.
* A. Khrennikov and I. Basieva, [*Towards Experiments to Test Violation of the Original Bell Inequality*](https://pmc.ncbi.nlm.nih.gov/articles/PMC7512796/), Entropy **20** (2018), 280, [DOI](https://doi.org/10.3390/e20040280). Theorem 1 and the following example supply the known geometric maximum of 3/2 before the subtraction in Bell’s (22). They do not serve as evidence for our inverse calculation.
* N. D. Mermin, [*Quantum Mysteries for Anyone*](https://www.informationphilosopher.com/solutions/scientists/mermin/Mermin_Mysteries_Anyone.pdf#page=6), Journal of Philosophy **78** (1981), pp. 402–403 for the settings and instructions. Reversing all of Bob’s colors turns the same-setting agreement convention into anticorrelation and the different-setting agreement rate of 1/4 into 3/4.
* J. F. Clauser, M. A. Horne, A. Shimony and R. A. Holt, [*Proposed Experiment to Test Local Hidden-Variable Theories*](https://doi.org/10.1103/PhysRevLett.23.880) (1969). [Scan](https://quantum.country/assets4/Clauser1969.pdf#page=2). We rederive the four-term estimate used for the scope control.

Sources checked 27 December 2026. The geometric optimization and the device precedents are credited here. This was a targeted review of the specified calculation, without a comprehensive search for previous versions of the deck classification.
