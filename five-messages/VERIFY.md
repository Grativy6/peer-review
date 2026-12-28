# Sources and verification

[Read the review](README.md) · [Proofs](PROOFS.md) · [Demonstration](https://grativy6.github.io/peer-review/five-messages/explore.html)

**Verdict.** Shannon’s five-word code works as written. The two-use receiver budget is an extra question we posed. The answer is exact for deterministic protocols of the specified form on the five-cycle channel. We do not claim an error in Shannon’s paper.

## Source boundaries

- Claude E. Shannon, [*The Zero Error Capacity of a Noisy Channel*](https://doi.org/10.1109/TIT.1956.1056798), IRE Transactions on Information Theory 2(3), 1956, 8–19. We inspected [Figure 2 and its five words](https://homepages.cwi.nl/~schaffne/courses/infcom/2014/Shannon_zeroerror.pdf#page=2) on printed page 9, PDF page 2. Figure 2 has one horizontal edge and one edge to the next row for each input, including the wrap at the bottom. The [CWI copy](https://homepages.cwi.nl/~schaffne/courses/infcom/2014/Shannon_zeroerror.pdf) has SHA-256 `e6ee5a8b30043800ead2fad0def68e83c6a102ce4085cb42ae0be97bc48806ef`. Source check and draft completed across 26–27 December 2026.
- László Lovász, [*On the Shannon Capacity of a Graph*](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf), IEEE Transactions on Information Theory 25(1), 1979, 1–7. The five-word construction and two-use upper bound are classical. Lovász settled the all-length pentagon capacity, with growth factor √5 per use. The [Cslib pentagon project](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Combinatorics/SimpleGraph/Pentagon.html) also documents a Lean treatment of the graph capacity. Our proofs concern a fixed block of two uses and the receiver's handoff.
- The question of what to preserve for later side information is related to [Witsenhausen’s characteristic-graph approach](https://doi.org/10.1109/TIT.1976.1055607). We used [Koulgi, Tuncel, Regunathan and Rose, 2003](https://scl.ece.ucsb.edu/sites/default/files/publications/d03_3_0.pdf) for context on the connection to coloring. In this particular problem the desired result is the original message. A merged pair is unsafe if one second digit would require different messages.
- Searches covering pentagon codes, strong squares, zero-error side information and interactive decoding identified related work. No claim of priority for the classification or protocol bound is made. No general rate theorem or feedback-assisted transmitter is under review.

## Exact computations

In this directory with Python 3.10+ run

~~~sh
python3 -B check.py
~~~

[check.py](check.py) checks each of the 53,130 five-element subsets of the 25 possible input words. It forms received pairs directly from both per-use choices and compares the surviving sets to the ten formulas. It generates 52 partitions of the five readings, one representative per partition before renaming labels. Their counts by size are 1, 15, 25, 10 and 1.

For each of the ten surviving codebooks, the program optimizes early decisions by counting occurrences and checks them again by scanning the transposed table. For the interactive problem, it groups second readings by question. Each question can choose a separate partition of first readings. A partition must decode all four occupied cells in every assigned column correctly. All 25 question and reply budgets from one to five agree with the theorem. The computation uses integers, no sampling. It does not optimize approximate decoding over other codebooks.

## Lean replay

Use a project already built with Lean 4.33.1 and Mathlib [0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Run from that project’s root.

~~~sh
lake env python3 -B /absolute/path/to/five-messages/replay.py
~~~

Append `--second /absolute/path/to/lean4lean` to use an additional kernel. [replay.py](replay.py) builds in a fresh output directory with warnings as errors. It checks the named dependency reports and module coverage for the bundled checker. It installs nothing.

| Module | Verified content |
| --- | --- |
| [Channel](Channel.lean) | Single-use upper bound, two-row counting, two-use upper bound, both coordinates bijective at five, Shannon’s construction |
| [Codes](Codes.lean) | Shape of every five-word set, ten distinct parameter choices and output relabeling |
| [Questions](Questions.lean) | Transfer between codebooks, marked-cell argument and lower bounds |
| [Frontier](Frontier.lean) | Three explicit plans, embedding in larger alphabets, exact budgets and the four-message control |
| [Check](Check.lean) | Ten importing examples |

The local run used the existing compiler and dependency paths. Four modules passed Lean’s checker and Lean4Lean (revision `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3`), which checked 104 declarations from imports. The 26 named dependency reports used only propext, Classical.choice and Quot.sound. The mathematical reading of the source figure and the average-error table remain separate from the formal proof.

## Browser controls

Open [the experiment](https://grativy6.github.io/peer-review/five-messages/explore.html). There are no network dependencies. Offline browser tests at 320, 390 and 960 pixels checked the reachable cells, summaries, guesses and result counts in all eight settings. An independent human referee is not claimed.
