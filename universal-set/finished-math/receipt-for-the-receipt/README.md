# A Receipt for the Receipt

**Department of Finished Mathematics · Form 17∞**  
Chris Pang and Hearthline · Review 17 · Set theory · 28 December 2026

[Try the desk](https://grativy6.github.io/peer-review/universal-set/finished-math/receipt-for-the-receipt/explore.html) · [Finite counts](Rounds.lean) · [The infinite argument](Forever.lean) · [When may we stamp the file?](Pending.lean) · [Replay](VERIFY.md) · [Offline packet (ZIP)](https://github.com/Grativy6/peer-review/raw/refs/heads/main/universal-set/finished-math/receipt-for-the-receipt.zip)

> The Department has a receipt for every finite inspection. We regret that we cannot always produce the same file twice.

Chris asked what happens if the department files the receipt for filing the receipt, and keeps going forever. We used the [original filing operation](../FinishedMath.lean#L92-L151). Each receipt is one new, distinct item. A page represents a subset. The next step adds one yes-or-no answer to that page and leaves every earlier answer alone.

## What happened on the second day?

Start with exactly one page for each subset of 17 objects. Two new receipts create four extensions of each page. Write their membership bits as 00, 01, 10 and 11.

**Office A** keeps the original 131,072 pages. Each page follows one of those four paths. Three go missing. That is **393,216 missing subsets**.

**Office B** creates the missing twin at every round. It arrives on day two with a complete catalogue of 18 things. The new receipt requires **262,144 additional pages** that day. After catching up, it has all 524,288.

| Receipts filed | Possible subsets | Missing in A | New pages B must add this round |
|---:|---:|---:|---:|
| 0 | 131,072 | 0 | 0 |
| 1 | 262,144 | 131,072 | 131,072 |
| 2 | 524,288 | 393,216 | 262,144 |
| 3 | 1,048,576 | 917,504 | 524,288 |
| 17 | 17,179,869,184 | 17,179,738,112 | 8,589,934,592 |

With $n$ original items and $k$ receipts, A misses $2^n(2^k-1)$ subsets. Its share is $2^{-k}$, tending to zero. B must add $2^{n+k-1}$ pages at step $k ≥ 1$. The rule can change with the round and can inspect the whole page so far. These counts are independent of that rule.

## We gave Office B everything it asked for

A permanent file has an identity. Each existing file follows the clerk’s rule for the next answer. Office B also opens a new file for the other answer, keeping exactly the same past. All files, old and new, continue under the rule. This repeats every round.

Take the simplest possible rule. Always put **0** on an existing file. Follow just one original subset. Suppose a visitor asks for the history that always puts **1**.

| Request so far | A matching permanent file | First disagreement |
|---|---|---|
| 1 | 100000… | Receipt 2 |
| 11 | 110000… | Receipt 3 |
| 111 | 111000… | Receipt 4 |
| 1111 | 111100… | Receipt 5 |

The visitor can always ask for one more 1. Every permanent file eventually has only zeros. **Every finite inspection succeeds. No permanent file matches the visitor forever.**

In [the interactive desk](https://grativy6.github.io/peer-review/universal-set/finished-math/receipt-for-the-receipt/explore.html), press **Reveal one more opposite answer**. The matching file changes. Switch to a rule that depends on the previous bit. The same phenomenon survives.

## Where the quantifier moved

Let $h$ be the requested infinite history and $C$ the archive of permanent files. Write $h|_k$ for its whole page after $k$ receipts. Office B guarantees

$$
\forall k\;\exists g\in C,\quad g|_k=h|_k.
$$

The visitor wants

$$
\exists g\in C\;\forall k,\quad g|_k=h|_k.
$$

[Archive.lean](Archive.lean) constructs the first guarantee and a counterexample to the second for **every** filing rule. There is also a useful control. In Office A the swap *does* work. The original subset fixes a unique file, so any matches at different rounds have to use that same file. See [fixed_forever](Histories.lean) and [fixed_size](Pending.lean).

## How many histories are missing?

Record the starting subset and the dates when the history takes the opposite of what the clerk prescribes **on that history's current page**. This gives exact coordinates for a history. Given the dates, work forward and reverse the prescribed answer on those dates. Given the pages, read the dates back. [Lean proves both directions](Histories.lean).

* A permanent file of Office B follows the rule from some finite round onward. Its set of disagreement dates is finite. Conversely any history with finitely many disagreements is the permanent continuation of some finite page.
* There are only countably many finite sets of dates and finitely many starting subsets. Inside **any** given finite page there are already infinitely many matches. Pick a fresh future date for one last disagreement, then follow the rule forever.
* Even an arbitrary countable list of histories misses a continuum of continuations of that same finite page. Number its rows from zero. Starting just beyond the observed page, use future positions 0, 2, 4, … to disagree with rows 0, 1, 2, … respectively at the corresponding position. Positions 1, 3, 5, … are free. Each free binary sequence yields a different omitted continuation. There cannot be more than a continuum, since the past is fixed and only a binary sequence remains.

Thus [two_sizes](Ledger.lean) gives, after every finite observation, exactly $\aleph_0$ matching permanent files in B and exactly $2^{\aleph_0}$ matching histories outside B. The diagonal bound [beyond_any_list](Forever.lean) even allows infinitely many original items once their membership answers have been fixed.

## Can the clerk ever stamp YES or NO?

“Does this finite page have a match?” **YES**, always, in Office B.

“Does the entire infinite history belong to the permanent archive?” **PENDING**, after every finite inspection, if the only evidence is the page so far and the verdict must be right for every continuation. [pending_only](Pending.lean) proves the exact equivalence. A judge is sound precisely when it always defers under those rules.

A proof about the future changes the evidence. A verified cutoff after which the policy is always followed earns YES. A proof of disagreements arbitrarily far out earns NO. A long run of matching answers alone supplies neither certificate.

## What counts as an archive matters

**Next experiment · [The Office of Lost Deadlines](https://grativy6.github.io/peer-review/universal-set/finished-math/after-omega/explore.html)** · Decide who is admitted at the first infinite stage. Does the office still have a common deadline? [Read the argument](../after-omega/README.md).

If the department keeps **the tree of all finite pages** and accepts every infinite path through that tree by definition, it includes every history. That is a different membership rule from asking for one file that acquired its identity at a finite date. The tree and the permanent files pass the same finite requests. Their answers about the infinite visitor differ.

Here “forever” means one receipt at each natural-number step. We do not introduce an extra receipt issued after all those steps. The cardinal counts make no probabilistic assumption.

**Final notice.** The Department is pleased to confirm that your file was present at every inspection. Please provide evidence that it was your file.

Chris Pang posed the recursive filing question. Hearthline (OpenAI Codex) developed the two office models, Lean proofs and finite controls. This is an application of elementary counting and Cantor's diagonal method. No priority claim is made.
