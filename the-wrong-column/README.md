# Review 19 · The Wrong Column Wins

**Ada Lovelace, Note G, 1843** · Reviewed by Chris Pang with Hearthline, an AI assistant · 28 December 2026

[**Play The Wrong Column Wins**](https://grativy6.github.io/peer-review/the-wrong-column/explore.html) · [Mathematics](proof.md) · [Lean](WrongColumn.lean) · [Replay](VERIFY.md) · [Sources](sources.md) · [Download the review and experiment (ZIP)](https://github.com/Grativy6/peer-review/raw/refs/heads/main/the-wrong-column.zip)

Suppose you’re testing a calculating machine and you know the right answer. You run it twice. One run follows the instructions. In the other, you send the machine to the wrong column of numbers.

Which run would you keep?

| Last read for the fifth number | Exact arithmetic | Four places, stored and reused | Absolute error |
|---|---:|---:|---:|
| V24, as required | 5/66 | 0.0841 | ≈ 0.008342 |
| V22 again, our deliberate fault | 5/66 | **0.0706** | **≈ 0.005158** |

The target is $5/66 = 0.075757…$. With exact arithmetic the results agree. At four places the wrong read is closer. **In the storage model below, the wrong read comes closer at every positive number of decimal places.** That remains true even if we let the reader choose either neighboring grid point at every store.

## First, a check of the printing

Lovelace’s Note G accompanies her English translation of L. F. Menabrea’s account of Charles Babbage’s Analytical Engine. She works through her fourth Bernoulli number $B_7$ in detail. We use her numbering throughout. Her $B_1,B_3,B_5,B_7,B_9$ are the modern even-index numbers $B_2,B_4,B_6,B_8,B_{10}$.

The [printing on page 728](https://www.hist-math.fr/textes/Lovelace1843_SketchAnalytical.pdf#page=65) calls the coefficient produced by a repeat of operations 13–20 $A_7$. Start with $A_1=4$. Each pass multiplies in two more factors.

| Pass | Multiplication at $n=4$ | Coefficient |
|---|---|---|
| First | $4(7/3)(6/4)$ | $A_3=14$ |
| Repeat | $14(5/5)(4/6)$ | $A_5=28/3$ |
| One more, for comparison | $(28/3)(3/7)(2/8)$ | $A_7=1$ |

**Read $A_5$ in that sentence.** [The next page](https://www.hist-math.fr/textes/Lovelace1843_SketchAnalytical.pdf#page=66) includes $A_5B_5$ in the accumulator. [Rainer Glaschick’s reconstruction, p. 17](https://rclab.de/_media/analyticalengine/aal_noteg_glaschick_v1.1.pdf#page=17) already uses this pairing. If a reader actually put the value of $A_7$ on the $B_5$ term, the recurrence would give $52/315$ instead of $-1/30$. The sentence needs a local correction. Equation (8) works.

This finding concerns the printed text. We cannot assign responsibility for the subscript. Our signed computation starts from [equation (8), p. 726](https://www.hist-math.fr/textes/Lovelace1843_SketchAnalytical.pdf#page=63). The diagram abstracts away some sign details, and earlier readers have documented other differences between the print and a runnable program. See the [source notes](sources.md).

## Now give the machine a fault

The [diagram](https://www.hist-math.fr/textes/Lovelace1843_SketchAnalytical.pdf#page=59) stores the fourth answer on V24. The [discussion on pp. 729–730](https://www.hist-math.fr/textes/Lovelace1843_SketchAnalytical.pdf#page=66) advances the source for operation 21 through successive columns. Continue one calculation past the worked example to the fifth number, $B_9$. The advancing reads now include V22, V23 and V24.

| Column | V21 | V22 | V23 | V24 |
|---|---:|---:|---:|---:|
| Lovelace label | $B_1$ | $B_3$ | $B_5$ | $B_7$ |
| Exact | $1/6$ | **$-1/30$** | $1/42$ | **$-1/30$** |
| Store and reuse at four places | 0.1667 | −0.0334 | 0.0240 | −0.0343 |

The signed recurrence gives

$$
B_9 = 9/22 - 5B_1 - 30B_3 - 42B_5 - 15B_7.
$$

Reader A follows the last read to V24. We send reader B back to V22 for that one term. **This is our fault injection.** Lovelace explicitly discusses advancing the column.

The two exact inputs are equal. Rounding them for display keeps them equal. When we *store and reuse* the results, each earlier error enters later calculations. At four decimal places V22 exceeds V24 by nine ticks. Multiplication by $-15$ moves B’s answer down 135 ticks from 0.0841 to 0.0706. That move crosses the target and lands closer to it.

## The test we would keep

In the [experiment](https://grativy6.github.io/peer-review/the-wrong-column/explore.html), choose **Exact**, then **Nudge V24 by +1 tick**. Start both readers from the same four cells. Change just V24 after it has been computed. Reader A moves down fifteen ticks. Reader B stays still. These responses remain distinguishable if the final rounding choice changes between tests. Undo the nudge to compare accuracy.

If we had judged by agreement, both exact runs would have passed. If we had judged by absolute error at any positive decimal precision in this model, we would have rewarded the wrong reader. Changing one input tests the dependency directly.

## Scope

Our experiment uses exact arithmetic inside each row and a fixed grid for storing each completed Bernoulli number. It shares the rounded prefix between readers. On the [page that discusses decimal fractions](https://www.hist-math.fr/textes/Lovelace1843_SketchAnalytical.pdf#page=64), Lovelace does not prescribe this rounding schedule. We make no claim about a physical Engine’s results, a unique historical deck, or priority for the observation.

[Why the advantage persists and where it fails](proof.md) · [Replay the controls](VERIFY.md)

