# The Office of Lost Deadlines

**Department of Finished Mathematics · Form 17ω · Set theory**  
Chris Pang and Hearthline · 28 December 2026

[Try the three windows](https://grativy6.github.io/peer-review/universal-set/finished-math/after-omega/explore.html) · [Proof map](MAP.md) · [Lean replay](VERIFY.md) · [Offline packet (ZIP)](https://github.com/Grativy6/peer-review/raw/refs/heads/main/universal-set/finished-math/after-omega.zip) · [Previous experiment](https://grativy6.github.io/peer-review/universal-set/finished-math/receipt-for-the-receipt/explore.html)

> Every visitor will be seen before closing. Management regrets it cannot offer a single earlier time by which everyone will have been seen.

We gave the department a new filing day, the day after infinitely many receipts. The first thing it needs is an admissions policy.

## The first missing visitor

Imagine the original 17 membership answers are fixed. Each receipt adds one bit. The office accepts every infinite sequence except **1111…**. The question is whether the first zero comes on an even receipt, numbering receipts from 1.

| Applicant | What we see after three receipts | First zero | Answer |
|---|---|---:|---|
| 111000… | 111 | 4 | YES |
| 111100… | 111 | 5 | NO |

Every admitted visitor eventually shows a zero. For *any* proposed finite deadline, put ones through that deadline, then arrange the first zero on either of the next two receipts. One visitor gets YES and the other gets NO. There is no common finite deadline.

Readmit the missing visitor. Now even if we assign a default answer to the all-ones file, no finite observation forces that answer for that visitor. The original promise that every individual would finish early has failed.

**The office can pass every finite inspection in either version. Admitting one extra file changes what the office can promise.**

## What time is it?

Here time measures available information. At time $t$ we see precisely the receipts at positions strictly below $t$. The starting subset is already available at time zero. No previous bit can be changed.

| Time | Evidence available |
|---|---|
| $n$ | The first $n$ receipt bits |
| $\omega$ | The entire first sequence indexed by the natural numbers |
| $\omega+1$ | That first sequence and one additional bit |
| $\omega+m$ | The first sequence and the first $m$ bits of a second sequence |
| $\omega+\omega$ | Both complete sequences, in that order |

Each block is countably infinite. The first precedes every bit of the second. [Clock.lean](Clock.lean) proves the order type of this schedule and checks what its observations reveal. This is a mathematical model of access. There is no physical machine here that runs for infinite time.

## The admissions theorem

Say an answer is *forced* at an observation when every admitted continuation of it gives the same answer. Take a closing time $a$. The two promises are

* **Individual.** For each admitted input there is some time $t<a$ at which its answer is forced.
* **Common.** There is a single $t<a$ at which the answer is forced for all admitted inputs.

We found the **least** closing time at which a yes-or-no question can meet the first promise and fail the second. Start with finitely many original items. Admit every possible second block. Vary only which first histories are allowed.

| First histories admitted | First possible split |
|---|---|
| Every history | $\omega+\omega$ |
| Any proper subcollection that still covers every finite page | $\omega$ |

In the [previous study](https://github.com/Grativy6/peer-review/tree/9a1b871a8b57b91e29f55eaba7008d6de39d9e53/universal-set/finished-math/receipt-for-the-receipt), the repaired office kept a permanent file for each finite page and extended it under a fixed policy. That archive is in the second row. Accepting all paths through the identical finite tree gives the first row.

[Admission.lean](Admission.lean) proves the difference, including the case where just **one** file is missing. For an arbitrary omitted history, ask for the parity of the first page on which a visitor differs from it. A disagreement can occur already at page zero if the old subsets differ. Every admitted visitor differs somewhere. Coverage of every finite page realizes both a late first disagreement and a first disagreement one step later.

### Why the full office has a deadline at the first limit

If every history gets its answer finitely, each history has an initial segment settling the answer for anyone with that segment. These segments cover the whole office. There are only finitely many starting subsets. At every later step there are just two choices.

Imagine no finite common deadline exists. Pick an initial subset on which the required time is unbounded. At each step choose a child on which it is still unbounded. At least one exists, since two bounded waits have a common bound. The infinite history so constructed never gets a decisive finite page. All histories are admitted, so this contradicts the individual promise.

[Deadline.lean](Deadline.lean) uses the equivalent compactness argument. It also proves that two rules settling finitely on *every* history must agree everywhere if they agree on all permanent files. The permanent files meet every finite page. A rule allowed to inspect a completed infinity can escape that test.

## Please stamp the next receipt

A coherent infinite history is exactly a subset of the original objects together with the natural-numbered receipts. This lets us reuse [the original filing operation](../FinishedMath.lean#L92-L151). At $\omega+1$ each admitted history receives one bit. Keeping that version omits the version with the opposite bit.

* Admit only the repaired office's permanent files. Countably many stamped pages are kept.
* Admit all histories. A continuum of stamped pages are kept.
* Either way, among all possible successor pages a continuum are omitted. With every history admitted, the omitted pages pair one-for-one with the kept pages.

[FirstLimit.lean](FirstLimit.lean) proves all three counts. Equal infinite cardinalities here do not define percentages.

For one possible full-history stamp, set the new bit to YES exactly when the history was already a permanent file. Reading that bit settles the old PENDING question. Calculating it is a separate matter. Every finite page admits both answers. This stamp and a clerk who stamps everything YES agree on every permanent file, yet disagree on all the others. The proof identifies what the bit must mean. It supplies no finite procedure for obtaining it.

## Why the second limit is different

Give the first block to one clerk. The first 1, at zero-based position $j$, selects drawer $j$ in the second block. If the entire first block is zero, use drawer 0. The question asks for the bit inside the selected drawer.

For a visitor who selects drawer 17, the second clerk has seen drawers 0 through 16 at time $\omega+17$. Flip drawer 17. Everything visible stays fixed and the answer changes. At $\omega+18$ the answer is forced.

[Drawer.lean](Drawer.lean) proves the exact time $\omega+j+1$ for every visitor. Each is strictly before $\omega+\omega$. There is no earlier time sufficient for everyone, because the first block can select any natural number. We explicitly allow the completed first block to be inspected. Recognizing its all-zero case is itself a limit operation.

No earlier closing time can give this split on the full office. At a successor closing time, the preceding instant works whenever each input finishes early. At zero nobody can finish early. The only other case below $\omega+\omega$ is $\omega$, handled by the compactness argument. Lean checks this with ordinal inequalities, including the least-time claim.

## How much should the first clerk tell the second?

Suppose the first clerk must seal one message before the second block is revealed. The second clerk can then see the entire second block. Decisions are exact. The message carries no information through timing or side channels.

For any question, two first blocks can safely share a message precisely when they demand the same answer for every possible second block. Think of each first block as specifying a response table. The minimum message alphabet has exactly as many values as there are distinct tables.

**If each input settles strictly before the second limit, a common earlier deadline exists exactly when some finite message alphabet suffices.**

* With a common cutoff $\omega+n$, the table only needs answers for $2^n$ second-block prefixes.
* With finitely many tables, fix each in turn. Compactness on the remaining binary block supplies a finite cutoff for that table. Take the largest cutoff.
* Even with no common deadline there are only countably many tables. Each belongs to some finite level. A natural-number message suffices, while no bounded number of bits suffices.

[Handoff.lean](Handoff.lean) and [Price.lean](Price.lean) prove the criterion and the exact message price. Without the individual promise, a constant message could leave the second clerk facing a question that requires the entire second infinity.

### Seventeen returns

Reverse the drawer experiment. The first clerk holds a table of arbitrary answers and the first $n$ bits of the second block supply the address. Sending the table takes $2^n$ bits. Two different tables can never share a message because the second clerk could receive an address on which they differ.

So the worst-case cost for questions settled by $\omega+17$ is exactly **131,072 bits**, or 16 KiB, to obtain one yes-or-no answer. Some questions cost much less. [The formal lower and upper bounds](Price.lean) use a single fixed-length message and allow arbitrary mathematical encoders. The browser uses a convenient binary ordering of the addresses. The proof works with any enumeration.

## Scope

Chris Pang proposed the trip past infinity. Hearthline on Dust developed the two admissions policies, examples, proofs and tests. We make no claim of priority. The mathematics uses compactness, ordinals and exact one-way communication. The result depends on the admitted histories, the order of observation and the requested answer. Changing any of those changes the question.
