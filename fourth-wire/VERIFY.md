# Sources and verification

[Review](README.md) · [Mathematics](PROOFS.md) · [Try the bench](https://grativy6.github.io/peer-review/fourth-wire/explore.html)

**Verdict on equation (9) for one output. Proved as written.** We retain the independence assumption and the common intended bit. We give a counterexample to replacing full independence by all three-flag product tables. That weaker test is our question.

## Source checks

Checked 27 December 2026.

* J. von Neumann, [*Probabilistic Logics and the Synthesis of Reliable Organisms From Unreliable Components*](https://doi.org/10.1515/9781400882618-003), in C. E. Shannon and J. McCarthy, eds., *Automata Studies*, Princeton University Press, 1956, pp. 43–98. We matched the publisher record and the [MIT-hosted scan](https://fab.cba.mit.edu/classes/862.22/notes/computation/vonNeumann-1956.pdf). The scan has 56 pages and SHA-256 `6752fae26c2e33e8a7e929e2de70366e8c16a926fba944bc9e5abd252e2f40cc`. Printed page numbers follow the original typeset chapter.
* [Page 62](https://fab.cba.mit.edu/classes/862.22/notes/computation/vonNeumann-1956.pdf#page=20) discusses dependence, then chooses a simpler independent failure model. [Pages 64–65](https://fab.cba.mit.edu/classes/862.22/notes/computation/vonNeumann-1956.pdf#page=22), §8.1–8.3.1, state the common intended state, the independent-input special case and the triplication bound. We inspect one of Figure 26’s outputs. Here $p$ stands for the common upper bound $\eta$ or the exact copy probability when specified, $e$ for the voter failure probability $\epsilon$, and $F$ for $f_\epsilon(\eta)$ in (9). Exact equality requires the actual rates used in the calculation.
* [Pages 66–68](https://fab.cba.mit.edu/classes/862.22/notes/computation/vonNeumann-1956.pdf#page=24) distinguish the heuristic iteration from the construction in §8.3.2. We verify the one-step improvement criterion behind $1/6$. We leave the later network construction and its separate guarantees outside this review.
* Karthik Natarajan, Arjun Kodagehalli Ramachandra and Colin Tan, [*Probability bounds for n random events under (n − 1)-wise independence*](https://arxiv.org/abs/2211.01596v1), v1, 3 November 2022. [Lemma 3, Corollary 4 and equations (2.3)–(2.6)](https://arxiv.org/pdf/2211.01596v1#page=3) give the alternating family and positivity restrictions. Here $n=4$, the subset indexes the flags equal to one and their parameter $s$ is our $d$. We reprove the four-variable comparison directly in Lean. The final error is the exclusive OR of a majority event and the voter fault, so we evaluate that event directly on the family. No priority claim is made for the application or the counter design.

## Exact finite controls

Run from this folder with Python 3, using only the standard library.

~~~sh
python3 -B check.py
~~~

[check.py](check.py) solves the integer histogram constraints starting at 1111, using a known neighbor at each step. Its count is at most one because a particular three-flag cell has count one. Both possible completions pass all 32 projection cells. The program then evaluates the physical raw bits by sorting each triple, using both truth values and all 16 fault patterns. The product law gives 31 errors per 128. The two endpoint laws give 30 and 34.

The conditional challenge tests all 289 ordered pairs from the 17 input mixtures $i/16$ for $i=0,\ldots,16$. There are 17 coincidences at the chosen setting and 272 separations after a change. At 25% ones the script enumerates all 65,536 Boolean monitors on the 16 raw patterns for the endpoint decks. Exactly two complementary rules attain the maximum absolute rate gap of $4/128$. These finite checks are separate from the continuous proofs.

Open [the experiment](https://grativy6.github.io/peer-review/fourth-wire/explore.html) with JavaScript enabled. The display uses exactly representable binary fractions. Offline tests at widths 320, 390, 795 and 1080 checked 3,400 displayed values at each width against the Python calculation. Both modes, all slider stops, four hidden-flag choices, reset, keyboard controls and the reveal were exercised.

## Lean replay

From the root of an already built [Mathlib checkout at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), using Lean 4.33.1, run

~~~sh
lake env python3 -B /absolute/path/to/fourth-wire/replay.py
~~~

For a second checker append `--second /absolute/path/to/lean4lean`. [replay.py](replay.py) works in a new temporary directory with warnings as errors. It checks the exact list of named dependency reports and replays each proof module with `leanchecker`.

| File | Obligation checked |
| --- | --- |
| [Majority](Majority.lean) | Truth table, product law, monotone bound, equation (9), strict one-step threshold |
| [Faces](Faces.lean) | Arbitrary tables with the same triple sums, one extra cell, change of risk |
| [Bounds](Bounds.lean) | Necessity and attainability of the whole interval, sharp guarantee, two cutoffs |
| [Readout](Readout.lean) | Raw wire law, balanced collision, off-center identification |
| [Counter](Counter.lean) | Optimal expected separation, uniqueness up to complement at nonzero separation |
| [Decks](Decks.lean) | Eligible family, both endpoints, full independence and exact interval of risks |
| [Mixes](Mixes.lean) | Two conditional laws, impossibility for any single known mix, two-rate recovery |
| [Control](Control.lean) | Output-only control, no need for triple checks for that repair, optimal bounded monitor |
| [Check](Check.lean) | Fourteen importing examples |

The local run checked eight modules, fourteen examples and 64 named reports. Reported dependencies lie in `propext`, `Classical.choice` and `Quot.sound`. Lean4Lean revision `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3` checked 149 declarations.

The formal model uses exact real weights on sixteen rows. Its Boolean flags specify how a single bit fails. The two-mix test assumes the same conditional behavior in both batches. Finite sampling, hidden changes in the hardware, correlations over time, physical voter implementation and verification of real instruments remain open. This is an AI-assisted self-review with mechanical and separately coded checks.
