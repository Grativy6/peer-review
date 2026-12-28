# Can a shuffle fix every zero?

[Review 20](README.md) · [Original pp. 150–152](https://upload.wikimedia.org/wikipedia/commons/b/b3/Condensation_of_Determinants%2C_Being_a_New_and_Brief_Method_for_Computing_their_Arithmetical_Values_%28IA_jstor-112607%29.pdf#page=1) · [Lean control](Signs.lean) · [Replay](check.py)

This is the question *before* the first successful condensation. The endpoint theorem starts after that success.

## All signs, all orders

Take a square of order at least five with every entry either $+1$ or $-1$. Choose a three-by-three window wholly inside it. For ordinary condensation to finish, the four adjacent two-by-two minors of that window and the three-by-three determinant itself must all be nonzero.

For neighboring sign rows, divide one row by the other column by column. Each ratio is a sign. A nonzero adjacent two-by-two minor forces successive ratios to differ. Thus if all four small minors survive, the ratios for the top two rows alternate, and the ratios for the bottom two rows alternate too. Their products are constant across the three columns. The top and bottom rows of the window agree up to a fixed sign. Its determinant is zero.

**Every ordering fails.** Permuting either axis leaves a sign matrix. At size four this obstruction need not occur. For instance the following matrix has determinant 16 and a nonzero central two-by-two minor, so its initial condensation works.

```text
 1  −1   1  −1
 1   1  −1  −1
 1   1   1   1
 1  −1  −1   1
```

The central minor is 2. The next-to-last table has rows $(4,-4)$ and $(4,4)$, so the final quotient is $32/2=16$.

## One addition does what 14,400 permutations cannot

For order five let $J$ be all ones and set $A=J-2I$. Its determinant is $3(-2)^4=48$, by the constant direction and the four-dimensional zero-sum space. The replay checks all $120^2$ pairs of row and column permutations. For 13,920 orderings the first failed divisor is a two-by-two minor. For 480 it is a three-by-three minor.

Replace row 3 by row 3 plus twice row 1, numbering rows from 1. It becomes $(-1,3,1,3,3)$. The new central two-by-two minors are $-4,2,2,-4$, the central three-by-three minor is 12 and the final result is 48. One row addition was necessary if the only free moves were permutations, and this one suffices.

Dodgson explicitly allows row additions in the opening rule. The example limits the permutation-only remedy. It leaves the broader method available.

## One new row per move?

The [discussion on p. 152](https://upload.wikimedia.org/wikipedia/commons/b/b3/Condensation_of_Determinants%2C_Being_a_New_and_Brief_Method_for_Computing_their_Arithmetical_Values_%28IA_jstor-112607%29.pdf#page=3) highlights the ability to copy old rows after a cyclic shift. It is exact for the one-place shift in the example. For a longer shift we need to specify what counts as a move.

The rows of the order-$k$ minor table correspond to consecutive windows of $k$ original rows. For a square of order $n$, set $L=n-k+1$. The old window starts are $0,1,\ldots,L-1$. After rotating by $t$ rows the starts are the same interval shifted by $t$ modulo $n$. For $0\le t<n$, the number of new starts is

$$
L-\max(0,L-t)-\max(0,L-(n-t))
=\min(t,n-t,k-1,n-k+1).
$$

The two subtractions are ordinary overlap and wraparound overlap. This counts rows whose source windows are new relative to the original table. It measures direct reuse, not the minimum possible arithmetic cost.

Our seven-row control has a single central zero in the order-three block. Every entry and adjacent two-by-two minor is nonzero. In order to move that zero to the top, transfer the first two input rows to the bottom. The order-three row windows change as follows, using 1-based labels.

| Before | After |
|---|---|
| 123 | 345 |
| 234 | 456 |
| 345 | 567 |
| 456 | **671** |
| 567 | **712** |

The last two rows give genuinely new numerical rows, $(29,87,123,151,43)$ and $(-119,-20,-74,62,23)$. The repaired table yields 8112. See the fixed input named **SEVEN** in [the script](check.py). A single one-place rotation adds at most one row per table. A whole repair can require multiple such rotations. This distinguishes the two readings of the labor estimate.

