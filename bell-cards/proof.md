# How much of the deck can we recover?

[Puzzle](README.md) · [Review](report.md) · [Replay](VERIFY.md)

## 1. From Bell’s comparison to three directions

Alice and Bob have local responses with values in $[-1,1]$ and use a common probability law independent of the settings. For four responses $a,b$ at Alice and $x,y$ at Bob,

$$
|ax-ay|\le |x-y| \le 2+bx+by.
$$

Indeed $2+bx+by-(x-y)=(1-b)(1-x)+(1+b)(1+y)\ge0$. Interchange $x,y$ for the other sign. Integrating gives

$$
|P(a,x)-P(a,y)|\le 2+P(b,x)+P(b,y).
$$

Here $P$ denotes mean product and the response letters stand for settings. Take $x$ to be Bob’s version of direction $b$ and $y$ his version of $c$. With perfect anticorrelation at $b$, this gives [Bell’s (15)](https://quantum.country/assets4/Bell1964.pdf#page=4). For approximation we keep the fourth entry.

Let $e$ bound the absolute errors from the four ideal singlet correlations. Write $u=a\cdot b$, $v=a\cdot c$, $w=b\cdot c$ for unit directions. The ideal entries are $-u,-v,-1,-w$. Two errors on either side yield [Bell’s (22)](https://quantum.country/assets4/Bell1964.pdf#page=5),

$$
4e\ge |v-u|+w-1.
$$

Bell can take $e=\epsilon+\delta$, where $\epsilon$ is the error against an angularly averaged target and $\delta$ bounds the change of the target under averaging. We use ideal directions and a direct correlation error. For $t=\|b-c\|$, the right side is at most

$$
t-t^2/2=1/2-(t-1)^2/2.
$$

Equality occurs for $b\cdot c=1/2$ and $a=b-c$. This gives $u=w=1/2$ and $v=-1/2$. Thus $e\ge1/8$. The geometric maximum before subtracting one is the known $3/2$ of [Khrennikov and Basieva, Theorem 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7512796/). See [Page199.lean](Page199.lean) for the integral comparison, propagation of errors, ceiling and numerical implication.

Flip the recorded sign at setting $b$ on **both** sides. This changes the sign of products with exactly one $b$ index and preserves absolute errors. The new target has diagonal −1 and all six off-diagonal entries +1/2. Equivalently the axes are $a,-b,c$, 120° apart. This is a relabeling of outcomes. We never assume the hidden device has a prescribed response at the reversed direction. Plugging the three equal off-diagonal entries straight into the unmodified difference in (15) would give zero.

## 2. An equality test on a single card

For the rest of the proof the outputs are signs $X_i,Y_j$ for $i,j=1,2,3$. The same probability distribution on six signs is used for all nine readings $R_{ij}=\mathbb E[X_iY_j]$.

This description also captures the correlations of bounded local response means with a factorized product at each hidden state. Given that state, independently draw each hypothetical sign with plus probability $(1+\text{mean})/2$. Conditional mean products are unchanged. Average these 64 conditional probabilities over the hidden law. This mathematical reduction of the correlation table makes no assertion that incompatible observables were jointly measured.

For a card define

$$
S=3\sum_{i\ne j}X_iY_j-2\sum_i X_iY_i
 =\sum_j (3\sum_i X_i-5X_j)Y_j.
$$

If Alice’s signs all agree, the three coefficients are all $4$ or all $-4$. The maximum is 12, reached only by repeating her signs on Bob’s side. If she has one plus and two minuses, the coefficients are $-8,2,2$ in the corresponding order. The maximum is again 12, reached only by reversing her signs. Negating the inputs gives the remaining case. Every other card scores at most 8.

Only **eight** cards attain 12. Let $p$ be the total mass outside those eight. If the largest correlation error is at most $e$, the target gives

$$
15-24e
=18(1/2-e)-6(-1+e)
\le \mathbb E[S]\le 12-4p .
$$

Consequently $e\ge1/8$ and $p\le6(e-1/8)$. For example an error of at most $0.13$ permits at most $3\%$ outside those cards. This bound alone does not identify a unique nearby deck.

At $e=1/8$ equality holds throughout. Each of the nine terms has nonzero coefficient and individual slack of the same sign. Therefore every diagonal is $-7/8$, every off-diagonal is $3/8$, and all other cards have zero mass. [Bell.lean](Bell.lean) · [Rigidity.lean](Rigidity.lean)

## 3. What the products cannot see

Group each winning card with its global sign reverse. Let $U$ denote the all-plus card, and $A,B,C$ the cards where Alice has exactly one plus, in position 1, 2 or 3 respectively. Write $s_i$ for the combined weight in pair $i$ and $d_i$ for the representative’s weight minus its reverse’s weight.

* At any equal setting only the $U$ pair gives product +1, so $s_U=(1+R_{11})/2=1/16$.
* At settings $(2,3)$ only the $A$ pair gives product −1, so $s_A=(1-R_{23})/2=5/16$. Cyclically $s_B=s_C=5/16$.

These four totals suffice to reproduce the table, regardless of the split inside each pair. Splitting every pair equally constructs an optimal balanced law. Together with the lower bound this proves optimality. A second law can put each pair’s entire weight on the representative, preserving every correlation. [Deck.lean](Deck.lean)

Now assume Alice’s three means are zero. The first gives $d_U+d_A-d_B-d_C=0$ and the other two are cyclic permutations. Subtracting shows $d_A=d_B=d_C$, then $d_U$ has the same value. Call this common difference $d$.

All three Bob means therefore equal $m=2d$. Inverting each sum and difference yields

| Pair | Representative | Its reverse |
| --- | ---: | ---: |
| $U$ | $1/32+m/4$ | $1/32-m/4$ |
| Each of $A,B,C$ | $5/32+m/4$ | $5/32-m/4$ |

The interval $-1/8\le m\le1/8$ is necessary and sufficient for nonnegativity. Bob’s mean at a single setting determines all weights. At $m=0$ the law is unique. The ambiguity returned by changing $m$ survives only if the record omits Bob’s individual frequencies. [Reveal.lean](Reveal.lean)

## 4. Exactly how many cards?

If $n$ equally likely cards realize the table, $n/16$ is the number in the constant pair. Thus $n=16r$ for a positive integer $r$. Suppose Alice is balanced. Let $j$ be the number of all-plus cards. The preceding formulas give the following multiplicities.

| Cards | Representative | Reverse |
| --- | ---: | ---: |
| Constant pair | $j$ | $r-j$ |
| Each mixed pair | $2r+j$ | $3r-j$ |

Every integer $0\le j\le r$ works. Bob has $n(1+m)/2=7r+2j$ pluses at each setting. Hence the exact count recovers $j$. The $r+1$ choices require $\lceil\log_2(r+1)\rceil$ fixed binary answers in the worst case, by counting possible strings and encoding the index $j$.

Bob is balanced exactly when $j=r/2$, so a fully balanced deck exists exactly at positive multiples of 32. At size 16 no function of the nine product averages and Alice’s means always gives Bob’s count. A single bit asking whether his count exceeds eight distinguishes the two laws. [Counts.lean](Counts.lean) · [Check.lean](Check.lean)

## 5. A control against overclaiming

The maximum of Bell’s three-direction expression is not the optimal obstruction over all directions. Use two orthogonal directions $a,b$ at Alice and $(a+b)/\sqrt2,(b-a)/\sqrt2$ at Bob. In the four-term inequality of §1 their ideal entries are $-1/\sqrt2,+1/\sqrt2,-1/\sqrt2,-1/\sqrt2$. Rearrangement gives

$$
e\ge (\sqrt2-1)/2>1/8 .
$$

This is a [CHSH-type comparison](https://doi.org/10.1103/PhysRevLett.23.880). It suffices to exclude a universal $1/8$ approximation. We do not determine the least possible uniform error over the entire sphere.
