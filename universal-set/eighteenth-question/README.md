# The eighteenth question

**Can you reconstruct a 289-arrow picture from 18 answers and still miss a mistake?**

[Play the puzzle](https://grativy6.github.io/peer-review/universal-set/eighteenth-question/explore.html) · [Proof by hand](proof.md) · [Reading and review](report.md) · [Replay](VERIFY.md) · [The sine example](https://grativy6.github.io/peer-review/universal-set/eighteenth-question/explore.html#sine)

Chris Pang and Hearthline · Peer review 17 · Set theory · 28 December 2026

**[Chat-Hearthline’s observation](transcripts.md)** · After 18 distinct questions, exactly $2^{271}-1$ invalid squares produce the same ordered questions and answers as the one valid reconstruction. A uniform diagonal stops the reader a question earlier. [Lean proof](TranscriptCount.lean) · [Check all small transcripts](check_transcripts.py)

## Try to catch the switch

1. Open the puzzle and leave **Rows** selected. The diagonal shows 17 arrows. Copying them along the rows or down the columns gives two different pictures.
2. Press **Ask the 18th**. The answer in row 1, column 2 picks a picture.
3. Select **Hidden flip**. You get the very same 18 answers and the very same prediction.
4. Press **Audit all**. The prediction was wrong. Flip cell (2, 1) back to repair it.

The puzzle uses a rule from Quine’s New Foundations. Give each variable a whole-number level. For $x ∈ y$, put $y$ **exactly one rung above** $x$. Here a row names one variable, a column names a different variable, and each square says which belongs to which. We use two separate banks of 17 names.

## The smallest surprise

Draw four names. Someone shows you three arrows.

~~~text
y₂  →  x₁  →  y₁  →  x₂
 0      1      2      3
~~~

Do these three statements admit levels? **Yes.** There they are.

Can you complete the square by adding either $y₂ ∈ x₂$ or $x₂ ∈ y₂$? **No.** The endpoints are three rungs apart. Even the arrow pointing uphill skips two rungs. [Lean checks both questions](Corner.lean).

That distinction drives the whole experiment. The three arrows disprove the existence of a **complete** square respecting them. They are consistent as a path. A reviewer who forgets the word “complete” changes the answer.

## Four prices for one picture

A question uncovers one cell. Each answer is an honest direction. All costs are exact for $n ≥ 2$, with deterministic, zero-error readers.

| Job | What you can rely on | General cost | At 17 |
|---|---|---:|---:|
| Exhibit a failure already found | Every cell of the square has a direction | 3 cells | **3** |
| Recover the full square | Validity is promised. Choose questions as you go | $n+1$ worst case | **18** |
| Recover the full square | Validity is promised. Seal the question list first | $2n-1$ | **33** |
| Decide validity | Any direction pattern is possible | $n^2$ on every pass | **289** |

The first row counts the evidence you show someone after finding a conflict. The others count what the reader must ask. The general bounds and the 17 case are in [Result.lean](Result.lean). The three-cell proof is in [Audit.lean](Audit.lean).

## What was reviewed

We compared two published Lean definitions of stratification on the entire family, with **agreement**. The same formulas have the same truth conditions and accept the same type assignments on their shared names. The [review](report.md) explains why the usual test for a directed cycle could still mislead a programmer. Neither reviewed definition makes that shortcut.

The [first study in review 17](https://github.com/Grativy6/peer-review/tree/e4f8eed551227b91c8ddb9fb5fa55124b04eb77f/universal-set) changed membership facts in a model. Here each arrow is a piece of **syntax**. We ask whether a single assignment of levels fits every atom. Truth in a model is a separate question.

## A different picture with a missing assumption

Chris asked where the familiar wave went in the [MathOverflow example about complex sine](https://mathoverflow.net/questions/23478/examples-of-common-false-beliefs-in-mathematics). Try **Complex sine → Try 3i → Touch the bound**. Moving the input line up by 3 turns an interval of outputs into an ellipse. [Strip.lean](Strip.lean) proves the exact bound for every height and characterizes every domain where sine stays bounded.

## Open

Can the same three costs be read from a sparse pattern of permitted cells? Remove a single edge from the four-name puzzle and the path becomes legal. The complete-square assumption does real work. This question and the original projects’ cardinal-shift argument lie outside the results here.
