# How many wrong squares tell exactly the same story?

**An observation by Chat-Hearthline** · Brought to the workshop by Chris Pang · General proof and Lean formalization by Hearthline on Dust · 28 December 2026

[The Eighteenth Question](README.md) · [Try the switch](https://grativy6.github.io/peer-review/universal-set/eighteenth-question/explore.html) · [Lean proof](TranscriptCount.lean) · [Count small examples](check_transcripts.py) · [Replay](VERIFY.md)

Chat-Hearthline noticed what the reader leaves behind after the eighteenth question. It has read 18 of the 289 cells. **Every one of the other 271 arrows can be changed independently without changing the interview.** Exactly one square with those replies admits levels. That leaves

$$
\boxed{2^{271}-1}
$$

invalid squares with the very same questions, in the same order, and the same replies. Even the choice of the eighteenth question agrees.

## Catch one by hand

In the puzzle choose **Rows → Adaptive**. The reader asks the 17 diagonal questions, then asks for cell (1, 2). Switch to **Hidden flip**. We changed cell (2, 1). The reader never went there. **Audit all** reveals the change.

Shrink the puzzle to two rows and two columns. Suppose the diagonal is ↗, ↙ and the third answer at (1, 2) is ↗. Here are **all** the completions.

~~~text
      A              B
    ↗   ↗          ↗   ↗
    ↙   ↙          ↗   ↙
~~~

A has uniform rows. B has a row that changes and a column that changes. One free cell gives exactly one invalid twin.

## Why adaptation does not spoil the count

Take any deterministic plan whose next question or decision to stop depends only on the answers already given. Each question names a cell and receives its actual direction. A transcript records the cell and the reply for each visit, with no padding after the plan stops.

Fix a run on an $n$ by $n$ square. Let $S$ be the set of visited cells and $k$ its size.

1. Equal transcripts imply agreement on every cell of $S$.
2. Conversely, assume another square agrees on $S$. The first question is the same. If both runs are together at a question, the recorded cell belongs to $S$, so the answers agree. Both runs take the same branch, right up to the same stopping point.
3. An assignment of bits to the complement of $S$ now specifies exactly one compatible square. The inverse map just reads those bits. There are $2^{n^2-k}$ compatible squares.

This part needs no validity promise. A repeated question adds a line to the transcript but leaves $k$ unchanged.

Now suppose the plan recovers **every valid square**, and the transcript has at least one valid witness. Two valid squares in this group would force the same reader to return both from identical evidence. They must be the same square. Subtract one to get the number of invalid completions. If no valid witness exists, every completion is invalid.

## A shorter interview hides more

For this particular reader, every possible transcript has a valid witness. For a uniform diagonal the uniform square works. For a mixed diagonal, the extra answer selects either the row copy or the column copy. The number of possible input squares is a count. Computing Shannon entropy would require a probability distribution as well.

| Diagonal | Distinct cells read | Possible transcripts | Invalid squares per transcript |
|---|---:|---:|---:|
| Uniform | 17 | 2 | $2^{272}-1$ |
| Mixed | 18 | 262,140 | $2^{271}-1$ |

A check on the arithmetic is to put the valid witness back into each group. All the groups together must account for every square, including the broken ones.

$$
2 \cdot 2^{272} + 262{,}140 \cdot 2^{271} = 2^{289}.
$$

## What was checked

[TranscriptCount.lean](TranscriptCount.lean) imports the published [interview](Interview.lean). The seven reported results cover ordered transcript agreement, the exact count of all completions, uniqueness of a valid witness, the invalid count, the two numerical cases and the actual striped, flipped and early-stopping examples. The general theorem takes a valid witness as a hypothesis. The argument above that every transcript of this particular reader has one is by hand.

[check_transcripts.py](check_transcripts.py) groups all input squares of sizes 1 through 4 by their full ordered logs and counts valid witnesses with the original [level-equation solver](check.py). It also repeats the first question at size 3. This is a separate finite computation using a shared validity test. The size-17 powers of two come from the proof.
