# The fourth run

**Chris Pang · with Hearthline** · Independent review 02 · 20 December 2026

[AutoformBench v1, Arnal et al.](https://arxiv.org/html/2611.33165v1) · [Lean proof](FourthRun.lean) · [Python replay](check.py) · [Download the offline explorer](https://github.com/Grativy6/peer-review/raw/refs/heads/main/autoformbench/explore.html)

AutoformBench ran two models three more times on 72 problems. For each model, all three repeats agreed on 69 problems. **How many of those 69 also matched the original run?**

For Gemini 3.7 Flash, every answer from **2 to 69** fits the counts in Appendix G, Tables 9 and 10. For GPT-5.6 Sol, every answer from **13 to 69** fits. The published 69/72 result concerns the three repeats. It holds in every example here.

![Two synthetic Gemini histories have the same repeat totals, yet only two tasks agree across all four runs in one history and 69 in the other.](fourth-run.svg)

These are limits on what the tables determine. We assume the panel met its Table 9 quotas and allow every pairing consistent with those counts. We make no assumption about how likely a pairing is. The observed four-run agreement is unknown from those summaries. Agreement here means the same binary solve result, even when two successful proofs differ.

| Model | Original successes on panel | Solved all three repeats | Failed all three | Mixed | Possible all-four agreement |
| --- | ---: | ---: | ---: | ---: | ---: |
| GPT-5.6 Sol | 43 | 42 | 27 | 3 | **13 to 69** |
| Gemini 3.7 Flash | 38 | 36 | 33 | 3 | **2 to 69** |

## Two histories with the same published counts

For Gemini, write a success as 1. The three repeat totals are 38, 36 and 38, with 39 problems solved at least once. This leaves 33 never solved. Of the 69 unanimous cases, the other 36 must have been solved every time. The remaining three patterns must be 101, 100 and 001, once each.

Keep **every repeat outcome fixed**. Choose which 38 of the 72 anonymous slots were original successes.

| Three repeats | Slots | Original successes in example A | Original successes in example B |
| --- | ---: | ---: | ---: |
| 111 | 36 | 2 | 36 |
| 000 | 33 | 33 | 0 |
| 101 | 1 | 1 | 1 |
| 100 | 1 | 1 | 1 |
| 001 | 1 | 1 | 0 |
| **Total** | **72** | **38** | **38** |

Example A has two four-way agreements, both successes. Example B has 36 successes and 33 failures in agreement. The same three-run summary admits both. Equivalently, fix the historical slots and permute the repeat patterns. The [checker](check.py) does this separately for each model on the same 72 slots, keeping even the joint historical labels fixed.

## Why the endpoints are exact

Let $N$ be the panel size, $h$ the number of original successes, $p$ the number always solved in the repeats and $f$ the number always failed. Mixed repeats can never count as four-way agreement. The tight bounds on the number $A$ of four-way agreements are

$$
\max(0,p+h-N) + \max(0,f-h) \le A \le \min(p,h) + \min(f,N-h).
$$

For the minimum, give the $h$ original successes to the always-failed group first, then the mixed group, then the always-solved group. This leaves only the two unavoidable overlaps in the lower bound. Reverse the order for the maximum. Neither assignment changes any repeat column. The same argument works for any number of repeats.

## Why there are no gaps

An exchange between a mixed task and a unanimous task can raise agreement by one. For example, move an original success from an always-failed task to a mixed task whose original outcome was failure. The always-failed task now agrees on all four runs. The mixed task still cannot agree.

If a direct swap between two unanimous groups would gain two agreements, use any mixed task as an intermediate step. If it originally failed, move the success into that slot and then out to the always-solved group. If it originally succeeded, move its success out first and refill it. Both paths gain one at each step. This lets us go from the minimum assignment to the maximum one unit at a time.

The [Lean proof](FourthRun.lean) gives an explicit allocation for any requested integer in the interval whenever at least one task is mixed. The condition matters. With one always-solved task, one always-failed task, one original success and no mixed task, only 0 and 2 are possible.

**What would settle the question?** For each model, report two counts. How many always-solved tasks were solved originally? How many always-failed tasks failed originally? Their sum gives the exact answer. A file keyed by problem ID with the original and repeat outcomes would let readers verify both counts directly.

## Replaying the panel description

[Published CSVs at the audited revision](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/leaderboard_data) cover 341 problems for each of nine configurations. Joining Sol and Gemini by problem ID yields the full historical column. Multiplying by 72/341 and distributing leftover slots to the largest fractional remainders reproduces every quota.

| Historical result | Full cohort | Panel quota |
| --- | ---: | ---: |
| Both solved | 173 | 37 |
| Neither solved | 134 | 28 |
| Sol only | 28 | 6 |
| Gemini only | 6 | 1 |

The sentence introducing Appendix G limits eligibility to problems both models had solved. That rule allows only the first row. Table 9 assigns **35 of 72** slots to the other rows. The counts support a straightforward clarification if the full cohort was intended. The reproducibility statement points to Appendix H for the IDs and seed. In v1 that appendix lists the mathematical sources. Confirm the actual panel and seed with the authors or a released selection file before treating these quotas as observed membership. Sections 6 and 7 use the same panel.

A separate accounting check found [one $358.8273 cost record](https://github.com/facebookresearch/autoformbench/blob/af1aa38fd44e019e566bce0b5a168609a886d8e6/leaderboard_data/fable-5.csv#L267). Figure 16 explains that the reported Fable cost includes inseparable retry usage. This record alone cannot establish a budget violation. We retain the published score.

## Reproduce

**Explore.** Download [explore.html](https://github.com/Grativy6/peer-review/raw/refs/heads/main/autoformbench/explore.html) and open it locally. Each tile shows a hypothetical original outcome followed by three repeats. The slider changes which tasks succeeded originally, preserving the model’s totals. Choose either model and select a tile to read its history. [Inspect the source](explore.html).

**Check the arithmetic.** Run these commands from this directory using Python 3.9 or newer and Lean 4. The scripts use the Python standard library. The Lean file imports only a core module. The first command uses the table numbers transcribed in the script.

```sh
python3 check.py
python3 test_check.py
lean FourthRun.lean
```

**Replay the data.** Download [the exact data revision](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6) and pass its root directory to the checker. It reads only `MANIFEST.csv` and nine files in `leaderboard_data/`.

```sh
python3 check.py /path/to/autoformbench
```

| Check | What it establishes |
| --- | --- |
| [FourthRun.lean](FourthRun.lean) | Sharp bounds on a three-group count allocation, attainability of each intermediate integer when a mixed task exists, and the two specializations from the panel, union and unanimity counts. Checked with Lean 4.28.0 (WebAssembly). |
| [check.py](check.py) | Three possible repeat histograms for Sol and one for Gemini. For each, constructs both endpoints while keeping run totals fixed. With CSVs, also verifies the nine solve totals and recovers all four historical counts and quotas. |
| [test_check.py](test_check.py) | Exhaustive comparison against individual binary outcomes on panels of one through four tasks, covering 1,829 combinations of historical count and repeat summary. |

The code does not rerun the models, grade their Lean proofs or establish which anonymous history occurred. A correction to the reported panel composition would require recomputing the numerical intervals.

**Contributors.** Christopher D. Pang directed the review. Hearthline (OpenAI Codex) developed the mathematical argument, wrote and ran the checks, and drafted the text. The benchmark and reported outcomes are the work of [Charles Arnal and coauthors](https://arxiv.org/abs/2611.33165v1). This is an independent technical note.
