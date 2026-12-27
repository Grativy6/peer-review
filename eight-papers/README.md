# Eight papers and one missing answer

**Review 13 · Chris Pang with Hearthline (OpenAI Codex) · 27 December 2026**

[Start with the erasure puzzle](erasure/README.md) · [Read the eight-paper report](family/report.md) · [Run the checks](#replay)

What does a proof still know after some of its data disappear? We followed this question through OpenAI’s [eight December 25 manuscripts](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/history.md#december-25-2026) on the Birch and Swinnerton-Dyer conjecture, then examined two of the steps behind the prime-sum estimate in Paper 7.

**Assessment.** The selected arguments survived our checks with the named inputs. We reproduced the finite calculation in Paper 8 and found a smaller conditional route through part of Paper 7. The full proof of BSD remains unverified here. Our examples test specific inferences, including tempting changes to the hypotheses.

## Try this first

Keep six edges. The source has four coordinates, with arithmetic modulo eleven. Readings 4 and 8 have been erased.

| Possible source | Six live readings | Low part at 4 | Edge 8 |
| --- | --- | ---: | ---: |
| (0, 0, 0, 0) | 0, 0, 0, 0, 0, 0 | 0 | 0 |
| (0, 0, 0, 1) | 0, 0, 0, 0, 0, 0 | 0 | 6 |

The low part at 4 is determined for every input. Edge 8 can take eleven values. Restore edge 4 and edge 8 is determined too. The same evidence can answer one question exactly and leave a different one completely open.

[**Download the edge experiment**](https://github.com/Grativy6/peer-review/raw/refs/heads/main/eight-papers/erasure/explore.html). Save the HTML file and open it locally. Try keeping edges 1, 3, 4 and 8. Even with both special readings present, the second edge can remain hidden.

## Three parts, one review

| Part | What we checked | Offline experiment |
| --- | --- | --- |
| [1 · All eight papers](family/README.md) | Selected calculations across 2,478 pages. A replay of 194 modular symbols gives determinant 11,600. [Referee report](family/report.md) | [Eight controls](https://github.com/Grativy6/peer-review/raw/refs/heads/main/eight-papers/family/explore.html) |
| [2 · One row for a moving test](trace-window/README.md) | [Proposition 1.4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L780-L805) needs a bound uniform in the test. Our real, rank-at-most-four variant can use seven source sides, conditional on the graph input and a relaxed endpoint estimate. [Derivation](trace-window/PROOFS.md) | [Degree and precision](https://github.com/Grativy6/peer-review/raw/refs/heads/main/eight-papers/trace-window/explore.html) |
| [3 · What survives erasure?](erasure/README.md) | [Lemma 5.2(2)](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2488-L2505) controls rank. APCI tests exact recovery. The [half-cut calculation](erasure/PROOFS.md#which-cuts-have-to-work) isolates a sufficient family of cuts for the later distribution estimate. | [Eight switches](https://github.com/Grativy6/peer-review/raw/refs/heads/main/eight-papers/erasure/explore.html) |

### How the two follow-ups fit

The moving-window proof compares costs before and after a change of observation. That comparison needs the distribution of costs among edges to be accurate in aggregate. We checked how the cheapest half of the outgoing weight enters the argument. The choice of edges depends on the costs and can change with the activation order.

A small total kernel is enough for that comparison. It need not let us decode every erased reading. Our finite example illustrates the distinction. The outstanding obligation is the simultaneous arithmetic realization of the required maps and uniform estimates, including the erasure bound for those adaptive selections.

## Replay

All three articles include their own instructions. [Family sources](family/VERIFY.md) · [Moving test](trace-window/VERIFY.md) · [Erasure and APCI](erasure/VERIFY.md)

Run from this folder for the manifest and exact Python checks. No packages are needed for this command.

~~~sh
python3 -B replay_all.py --finite-only
~~~

For the formal checks use a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1. Run from that checkout’s root.

~~~sh
lake env python3 -B /absolute/path/to/eight-papers/replay_all.py
~~~

Append `--apci /absolute/path/to/Interface.lean` to test the client of [Christopher D. Pang’s APCI interface](https://github.com/Grativy6/PAL-Lean-Audit/blob/421a01dff3bc001271205942cf6a140dfdc8bdce/projects/APCI/APCILeanAudit/Interface.lean). That unchanged file is an external input. Add `--second /absolute/path/to/lean4lean` for the second verifier. The runner does not download anything. The optional inventory of all upstream PDFs and sources is described [separately](family/VERIFY.md#eight-sources).

With the APCI integration we checked **22 local Lean modules**, 34 importing examples and 95 named dependency reports. The three Lean4Lean runs checked 65, 97 and 126 declarations respectively. These are local companion results. They do not formalize all eight upstream manuscripts.

*The review is an AI-assisted sequential self-review of public sources, including model-produced mathematics. No independent human referee, upstream endorsement, priority or access to private model records is claimed.*
