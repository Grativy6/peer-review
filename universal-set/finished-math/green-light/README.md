# The Green Light

**Form 17-B · Department of Finished Mathematics · Review 17 · Parody**

[Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 30 December 2026 · AI-assisted mathematics

[**Play Form 17-B**](https://grativy6.github.io/peer-review/universal-set/finished-math/green-light/explore.html) · [Gallery](https://grativy6.github.io/peer-review/#green-light) · [Lean](GreenLight.lean) · [Rocq](GreenLight.v) · [Offline ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/universal-set/finished-math/green-light.zip)

> Continuum limits are resolved. Lean said so. We took the limit of the checkmark.
>
> The Department regrets losing the attached number.

## How long would you like to inspect us?

Pick any finite cutoff. Both files pay exactly 1 through that row, starting at row 0. Afterwards A keeps paying 1. B pays $n/(2^n-1)$. Every payment in either file is positive. On every row a clerk records 1 for a positive payment and 0 otherwise.

If inspection ends at 17, row 20 looks like this.

| File | Payment | Above zero? | At least half? |
| --- | ---: | --- | --- |
| A | 1 | Yes | Yes |
| B | 20/1,048,575 | Yes | No |

**The clerk can keep every light forever and still lose the answer.** Is there one fixed positive amount reached arbitrarily late? A always reaches 1. B eventually falls below any positive amount because its denominator grows exponentially. For this promised pair, asking about half three rows after inspection separates the files at every cutoff.

Write $L(x)=1$ for positive $x$ and $L(x)=0$ otherwise. The whole joke fits in one line.

$$
\lim_{n\to\infty} L(B_n)=1\qquad\text{but}\qquad L\!\left(\lim_{n\to\infty} B_n\right)=0.
$$

The light jumps at zero. Moving it through the limit needs a justification.

## The appeal

The Lean theorem `continuum_limits_are_resolved` proves convergence of the **lamp** to 1. Replace the requested type with `FloorOften (reading False 17)` and the very same proof term fails. [Read the rejection](replay.txt).

For any proposition $P$, Lean's `reading` classically selects A if $P$ holds and B otherwise. The lights converge to 1 either way. The theorem `appeal` proves that a fixed positive amount recurs arbitrarily late **if and only if $P$**. So the green report can accompany any proposition and its negation. It settles neither. The selector does not compute the truth of $P$.

Rocq gets a Boolean switch and exact integer pairs. It asks whether some fixed $1/k$ with integer $k\ge1$ is met arbitrarily late. That expresses the same floor question since every positive real dominates some $1/k$. The independent arithmetic proof uses $2^n\ge n^2$ from row 4 onward. The two versions meet at the mathematical statement. Each checker sees only its own version.

## Where the shrinking payment came from

In a workshop example from Room B, a signal lights up at a single corner of an $n$-dimensional cube of fair signs. Put $p=2^{-n}$. Flipping one sign changes the indicator at just two corners. A weight of magnitude at most 1 can make the mean weighted difference at most $2p$ in magnitude. Weighting by the sign being flipped attains that value. Sum the $n$ squared means and divide by four times the variance. The fraction is $n(2p)^2/(4p(1-p))=n/(2^n-1)$.

The proofs here start with that scalar formula. The example illustrates a loss of information when a number is reduced to a verdict. It makes no claim about a physical continuum limit or another author's formalization.

[The two proof statements and replay instructions](VERIFY.md) · [Map and credits](MAP.md)
