# Review 20 · Off with which row?

**Charles L. Dodgson (Lewis Carroll), 1866** · Reviewed by Chris Pang with Hearthline, an AI assistant · 28 December 2026

[**Play both systems**](https://grativy6.github.io/peer-review/off-with-which-row/explore.html) · [Proof and sharp bound](proof.md) · [The printed examples](printing.md) · [Can a shuffle fix it?](restarts.md) · [Lean and replay](VERIFY.md) · [Offline ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/off-with-which-row.zip)

**You’ve found the first unknown. Which equation can you afford to forget?**

On [page 154](https://upload.wikimedia.org/wikipedia/commons/b/b3/Condensation_of_Determinants%2C_Being_a_New_and_Brief_Method_for_Computing_their_Arithmetical_Values_%28IA_jstor-112607%29.pdf#page=5) of *Condensation of Determinants*, Dodgson substitutes the first answer into the first $n-1$ equations. On [page 155](https://upload.wikimedia.org/wikipedia/commons/b/b3/Condensation_of_Determinants%2C_Being_a_New_and_Brief_Method_for_Computing_their_Arithmetical_Values_%28IA_jstor-112607%29.pdf#page=6) he says there is no further danger from zeros. There are two ways to read that assurance.

- **Can we finish each subsequent table of determinants?** Yes, under the original successful augmented condensation. Its interior divisors remain available.
- **Can we always read off the next unknown?** No. The table can finish perfectly and give $0=0$. The rows we kept may have lost the information we needed.

We found a repair using one zero test on a value the calculation already produced. This keeps the order of the unknowns and the order of the surviving equations.

## Try it by hand

In each row below, the four entries on the left multiply $x,y,z,w$. Read either system with the same right-hand side.

| Row | System A | System B | Right-hand side |
|---|---|---|---:|
| 1 | **2, 1**, 1, 1 | **1, 2**, 1, 1 | 8 |
| 2 | 1, 1, 1, 1 | 1, 1, 1, 1 | 7 |
| 3 | 3, 2, 3, 4 | 3, 2, 3, 4 | 23 |
| 4 | **1, 3**, 3, 4 | **2, 2**, 3, 4 | 22 |

Both coefficient determinants are 1. Both systems have the unique solution $(1,1,2,3)$. Even their row sums and column sums agree.

In A, subtract row 2 from row 1. This gives $x=1$. Substitute it. The first two equations now say exactly the same thing. Keep the first three rows as instructed, and all you have is

$$
y+z+w=6, \qquad 2y+3z+4w=20.
$$

Both $(y,z,w)=(1,2,3)$ and $(2,0,4)$ fit. The fourth equation would have separated them.

In B, subtract row 4 from row 3 to obtain $x=1$. The duplicate is now at the bottom. Keeping the first three equations works. Keeping the last three loses the same distinction as before.

## What survived the calculation?

Dodgson writes the constants on the left. For $m$ unknowns the final two determinants $S,T$ give $(-1)^m S x_1=T$. The displayed receipt for our test contains

| Retained information | A and B |
|---|---|
| Right-hand sides | 8, 7, 23, 22 |
| All original interior divisors in order | 1, 1, 1, 2, 3, 4, 1, 1 |
| Final pair $(S,T)$ | $(1,1)$ |
| First unknown | $x=1$ |

**No deterministic choice from this receipt can save both systems.** One needs the top row dropped, the other the bottom. This is an application of [APCI](https://doi.org/10.5281/zenodo.21923290). The restriction to these fields matters. The full tables differ.

## The missing bit was already on the page

The next-to-last tables have two rows and three columns.

| | A | B |
|---|---|---|
| Top | 1, **0**, −1 | 0, **1**, −1 |
| Bottom | −2, **1**, 1 | −1, **0**, 1 |

The bold entries are the two possible next coefficient determinants. The top one belongs to the first three equations.

1. **Is the upper bold entry zero?** If so, drop the top equation. Otherwise drop the bottom equation.
2. Next time, **drop from the opposite end**.
3. After that, **either end is safe**.

In A, drop top then bottom. In B, drop bottom then top. Both paths have kept exactly the same middle equations by the time $z$ comes up. Either remaining row gives $w=3$ after substitution.

There are eight ways to choose ends three times. Exactly two succeed in each system. For any eligible system with at least three unknowns, at least **one quarter** of all such sequences succeed. We give positive integer systems that attain this bound at every size from four onward. [The argument and construction](proof.md) explain why.

## Back to 1866

The [source check](printing.md) compares pages 151–155 with the modern transcription. The worked answers survive two local arithmetic discrepancies. The [restart study](restarts.md) tests a different question raised by the same paper. Every ordering of one five-row example fails, yet a single allowed row addition rescues it.

[Read the Lean proof of the general repair](Endpoints.lean) · [The one-bit test](Twins.lean) · [Counting successful schedules](Count.lean) · [Arithmetic and sign matrices](Signs.lean)

## Scope

Exact arithmetic, a nonsingular coefficient matrix and successful initial condensation of the **whole augmented table** are essential hypotheses of the repair as stated. It chooses between two ends after each substitution. It does not establish numerical stability or interpret a singular system. The historical and mathematical readings are separated in [the verification guide](VERIFY.md).

