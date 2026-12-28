# What was checked

[Review](README.md) · [Proofs](PROOFS.md) · [Explorer](https://grativy6.github.io/peer-review/one-more-shuffle/explore.html)

**Primary verdict — proved as written for the limiting claim in the specified experiment.** The advantage means the probability of finding the card minus the blind success rate. The paper describes a limiting pattern after Table 2. Our derivation supplies a proof of that observation. The six-card example rules out a stronger finite interpretation. We found no error in the limiting statement.

## Record and scope

Checked 26 December 2026. Dave Bayer and Persi Diaconis, [*Trailing the Dovetail Shuffle to Its Lair*](https://doi.org/10.1214/aoap/1177005705), *Annals of Applied Probability* 2 (1992), 294–313. [Journal scan](https://www.stat.berkeley.edu/users/aldous/157/Papers/bayer_diaconis.pdf), SHA-256 `ce80f882f97d0319c1f0592e432960506baf25f89ab99474c664dde058ab5dd9`. Page links include the scan’s cover sheet. DOI metadata and the journal heading agree.

| Source | Obligation | Result |
| --- | --- | --- |
| [Theorem 1, p. 294](https://www.stat.berkeley.edu/users/aldous/157/Papers/bayer_diaconis.pdf#page=2) and [Theorem 3, p. 301](https://www.stat.berkeley.edu/users/aldous/157/Papers/bayer_diaconis.pdf#page=9) | Translate a forward shuffle into ranks of independent digits | Passed by counting. Descents are in the list of positions by face value. |
| [Table 1, p. 296](https://www.stat.berkeley.edu/users/aldous/157/Papers/bayer_diaconis.pdf#page=4) and [Table 3, p. 309](https://www.stat.berkeley.edu/users/aldous/157/Papers/bayer_diaconis.pdf#page=17) | Compare full-deck total variation at the printed precision | All 70 entries match, with the 52-card row also matching Table 1. |
| [§2, pp. 297–298](https://www.stat.berkeley.edu/users/aldous/157/Papers/bayer_diaconis.pdf#page=5) | Ascertain the order of operations and the scoring rule | The numerical experiment shuffles first, cuts uniformly, moves the top card and cuts again. The earlier stage performance has a later shuffle. |
| [p. 298, observation preceding Table 2](https://www.stat.berkeley.edu/users/aldous/157/Papers/bayer_diaconis.pdf#page=6) | Does the ratio of successive excesses over chance tend to one half? | Yes. The proof works for any fixed, independent insertion law with positive probability of changing the circular order. |
| Table 2, 26 guesses | Count sufficient events at two, three and four riffles | Conditional on taking the number of cards passed to be binomial with 51 trials and probability 1/2. The paper specifies a binomial position without giving the precise indexing convention there. |
| Original random trials, an optimal guessing strategy, other shuffling habits, asymptotic cutoff theorem for growing decks | Separate questions | Outside this review. |

### Context and prior work

- The authors credit Charles Jordan for *Premo*. [Possibly Wrong, 4 April 2011](https://possiblywrong.wordpress.com/2011/04/04/analysis-and-a-variant-of-the-premo-card-trick/) studied the difference between moving before and after the last riffle, including dependence on the move length. This gives a concrete reason to fix the experiment precisely.
- Jason Fulman, [*Affine Shuffles, Shuffles with Cuts, the Whitehouse Module, and Patience Sorting*](https://doi.org/10.1006/jabr.2000.8339), *Journal of Algebra* 231 (2000), 614–639, [author manuscript, §3, Theorem 2](https://dornsife.usc.edu/jason-fulman/wp-content/uploads/sites/224/2023/06/ShuffleCut.pdf#page=9), SHA-256 `1534d6f933a93f986f8361c0912110ead0759cfd97cd93efa5f7a03ea7920079`. The cyclic-descent formula there is closely related. We avoid transferring a result between cut conventions. Here both positions and names are rebased at the chosen card and the digit translation is proved directly.
- Readers have [asked how seven compares with the asymptotic scale](https://math.stackexchange.com/questions/1599929/shuffle-deck-7-times-or-8-55-times). [Quanta, 17 June 2026](https://www.quantamagazine.org/seven-perfect-shuffles-randomize-a-deck-of-cards-but-how-many-sloppy-ones-20260617/) discusses renewed interest in the model. Our review is self-initiated.
- Targeted searches for Premo, Jordan’s card trick, the winding number, Bayer–Diaconis Table 2 and the halving observation located simulation work and related shuffle formulas. This was a bounded English-language search. No priority claim is made.

## Exact replay

Python 3.10 or newer, standard library only. Run in this directory.

```sh
python3 -B tables.py
python3 -B check.py
python3 -B odds.py
python3 -B windows.py
```

1. [tables.py](tables.py) groups complete arrangements by the number $r$ of rising sequences. The Eulerian counts $E(n,r)$ are obtained both by inserting the largest element in a position permutation and by the alternating sum $\sum_{i=0}^{r-1}(-1)^i\binom{n+1}{i}(r-i)^n$. With $a=2^m$ the total variation distance is

$$
\frac12\sum_{r=1}^n E(n,r)\left|\frac{\binom{a+n-r}{n}}{a^n}-\frac1{n!}\right|.
$$

   The per-arrangement probability decreases weakly in $r$, so the event where it exceeds $1/n!$ attains the distance. The code checks the exact mass, that event and rounding for $m=1,\ldots,10$ at sizes 25, 32, 52, 78, 104, 208 and 312. We compared the resulting decimals with the paper separately.
2. [check.py](check.py) starts from actual ordered decks and repeats binary interleavings with multiplicity. For each size 3 through 7 and each shuffle count 0 through 3 it compares every full arrangement and the distribution obtained by choosing each card as pivot against the formulas. It checks every reduced permutation, slot and nontrivial guess count, including both null slots, the two reflections, the ranking change, uniform ties, the sufficient score test and the grouped success identity. The five sizes contribute 6, 24, 120, 720 and 5,040 reduced deck/slot pairs.
3. [odds.py](odds.py) checks the endpoint formula against every word of length 2 through 7 over alphabets of sizes 1 through 4. It computes the span bounds by integers for the 52-card game.
4. [windows.py](windows.py) builds the joint counts of initial winding and endpoints by an independent recurrence. Direct permutations check the recurrence for lengths 2 through 7. For 51 remaining cards the span calculation matches the first program to all twelve displayed places. The winding calculation improves it. Both programs report lower bounds. Neither uses simulated draws.

Open [the experiment](https://grativy6.github.io/peer-review/one-more-shuffle/explore.html) in your browser. One screen computes the 32 one-riffle deals. The slider compares the two closed formulas. The page needs no network connection. The three tested widths were 320, 390 and 960 pixels.

## Lean replay

Use Lean **4.33.1** with Mathlib [0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) already built. Run from the root of that Mathlib project.

```sh
lake env python3 -B /absolute/path/to/one-more-shuffle/replay.py
```

Optionally append `--second /absolute/path/to/lean4lean`. The [runner](replay.py) uses a fresh temporary output directory. It checks the compiler revision, builds with warnings as errors, replays every named proof module through `leanchecker` and rejects unexpected axioms in the named client reports. It installs nothing.

| Module | Checked content |
| --- | --- |
| [CardRank](CardRank.lean) | Linear insertion, winding change, jump of the selected score, rival bounds, and monotonic rank under a common tie ordering. |
| [Budget](Budget.lean) | Digit translation and inverse, cyclic key arithmetic, total score, sufficient rank test, two simple numerical inequalities. |
| [Riffle](Riffle.lean) | Reversal identity, adjacent product difference, positive leading coefficient, halving limit for paired data and the oddness criterion given a mirror. |
| [Six](Six.lean) | Enumeration of the 32 patterns, the four exceptions, the 61/64 check, permutation coverage, credit table and polynomial. |
| [Check](Check.lean) | Six importing examples and 20 axiom reports. |

The four proof modules passed the bundled checker and Lean4Lean at revision `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3`, which checked 179 declarations from imports. Dependency reports used only `propext`, `Classical.choice` and `Quot.sound`. The client was elaborated separately.

**Formal boundary.** The Lean limit takes a finite system of pairs with nonnegative weights, nondecreasing success on rises and at least one strict rise of positive weight. Its row omits the common factorial, which is absorbed in the pair mass. Its oddness lemma takes a mirror preserving the gain. The construction of this system from random decks, the averaging over priorities, the stars-and-bars law and the bijections that furnish strictness and symmetry are written mathematics in [PROOFS.md](PROOFS.md). The 52-card endpoint counts and full-deck distances are exact Python calculations. There is no end-to-end Lean theorem about a simulator.

This is an AI-assisted self-review with separate computations and two kernel implementations. No independent human review is claimed.
