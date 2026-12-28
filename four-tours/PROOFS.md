# What the four statistics determine

[Review](README.md) · [Explorer](https://grativy6.github.io/peer-review/four-tours/explore.html) · [Checks and source versions](VERIFY.md)

## Why 24 choices suffice

Give the grid 3 rows and 50 columns of vertices. A tour is an undirected edge set. Starting point and direction do not distinguish tours.

Cut between any two consecutive columns. A cycle crosses a cut an even number of times, by summing degrees on one side. A spanning cycle must cross. There are only three candidate edges, so **exactly two** are present. Record the missing row.

Both vertical edges at each end of the strip are forced by the corners. Thus the first and last cuts miss the middle row. At an interior column the cuts on either side supply four horizontal incidences in total. The three vertices need six incidences. The remaining two are the endpoints of exactly one vertical edge. Their locations are the two missing rows, so one missing row must be the middle and the other must be an outer row.

The missing rows therefore alternate between middle and outer. Number the 49 cuts from 1. Every odd cut uses both outside edges. Each even cut retains just one of them. Conversely the perimeter detours in the [pencil test](README.md#a-pencil-test) insert each pair of middle vertices into one edge of a single cycle. These replacements use disjoint vertex pairs and cover every previously missing vertex. The outer-edge choices also fix every vertical edge. This proves the bijection.

There are $N=2^{24}$ words. Give each retained top edge on an even cut a 1. Its count is $K$. The two boundary lengths are $25+K$ and $49-K$. Along a boundary, the cell immediately inside the grid belongs to the polygon precisely when its outside edge is in the tour. In the paper’s binary matrix this gives the two sums of ones. Reversing the order of the 49 slices in the implementation leaves both sums unchanged.

[WidthThree.lean](WidthThree.lean) proves the inverse maps, cardinality and readouts once the missing-row rule is given. The cut argument and the geometric interpretation above are the bridge from the graph.

## Check of the ideal sampler

For three rows, each slice has two cells. The admissible nonempty slices are 11, 10 and 01. Each has a single connected run. Applying the package’s forbidden-square test with zeros outside, the only start and end slice is 11. A 11 can go to 10 or 01, each of which must go to 11. These transitions have one overlapping cell, so the connectivity and cycle tests on the partition state introduce no further choice. There are 49 interior letters between the two artificial endpoints of a 50-step walk.

For a state $v$ with $r$ transitions left, let $C(v,r)$ count completions to the terminal state. It is one at the terminal state for $r=0$ and zero at other states for $r=0$. For $r>0$ it is the sum of the successor counts. The ideal rule chooses successor $u$ with probability $C(u,r-1)/C(v,r)$ whenever the denominator is positive. Along a complete walk these factors telescope to the reciprocal of the total number of walks.

Here the two continuations at every genuine choice have equal counts. Zero-completion moves, including a premature move to the sink, have probability zero. Every word therefore receives $2^{-24}$. This checks the mathematical rule for this strip, conditional on drawing from the stated probabilities. It explains why the method can be correct even though the summary statistics cannot prove it.

## Why four is sharp

Let $X=K-12$. The two readouts are $37+X$ and $37-X$. For uniform words the integer $K$ has probabilities $\binom{24}{k}/2^{24}$. Its centered powers of orders 0 through 4 average to

$$
(1,\ 0,\ 6,\ 0,\ 105).
$$

The first entry is normalization. The last two standardized moments are $0$ and $105/6^2=35/12$. The exact theoretical skewness is zero. The sample file’s theoretical line has a tiny numerical residual.

The proposed law uses $X=-9,-3,1,5$ with integer weights $8,735,1302,195$ divided by 2240. Its weighted sums through order four are $2240,0,13440,0,235200$. Thus both sides match all four statistics. [FourTours.lean](FourTours.lean)

**A four-line obstruction to three tours.** Pad any three or fewer centered readings with repetitions or zeros to get integers $a,b,c$ in $[-12,12]$. For every law with those target moments,

$$
\mathbb E[X(X-a)(X-b)(X-c)] = 105+6(ab+ac+bc).
$$

The polynomial vanishes at the proposed readings. Yet the number on the right is 3 modulo 6, hence has absolute value at least 3. This rules out any law supported on three or fewer readings, even with arbitrary real probabilities.

**The strongest possible probability gap.** Write $U$ for the uniform law on complete words. For a set $S$ containing at least four words, $P(S)-U(S)$ is at most $1-4/N$. For a set of at most three words, choose its readings as the roots above. The absolute polynomial value is at most $12\cdot24^3=165888$. Thus $P(S^c)\ge 3/165888 >4/N$. That gives the same bound on the positive difference. Apply it to the complementary event for the other sign.

Taking $S$ to be the four ticket tours attains $1-4/N$. This is the maximum total variation over **all** laws with the target moments. [SharpDistance.lean](SharpDistance.lean)

## Seven tours for two batches

### Recover the integer data

The package computes statistics of the empirical distribution, so its variance has denominator 200. It uses ordinary kurtosis, with no subtraction of three. The two simulated rows in [the supplied output](https://sites.math.rutgers.edu/~zeilberg/tokhniot/oVolker4.txt) start as follows. Values here are shortened for reading. The [checker](check.py) keeps every displayed digit.

| Measured side | Mean | Standard deviation | Skewness | Kurtosis |
| ---| ---: | ---: | ---: | ---: |
| First | 37.100 | 2.334524 | 0.136287 | 3.306769 |
| Second | 36.975 | 2.296601 | 0.060314 | 2.900470 |

Suppose the two rows described the same 200 draws. Each paired measurement would sum to 74. The two displayed means add to 74.075. The code explains the difference. The loop in `Paper3` invokes `CheckRandHP` once per side, and each invocation samples its own batch. No independence assumption is needed for compatibility.

For a readout $Y$ put $L=Y-37$. Let the displayed statistics be $\mu,\sigma,g,h$. Set $\delta=\mu-37$ and define $c=(1,0,\sigma^2,g\sigma^3,h\sigma^4)$. Binomial expansion gives the integer sums

$$
S_r=\sum_{\ell=1}^{200}L_\ell^r
=200\sum_{j=0}^r \binom rj\delta^{r-j}c_j,\qquad 0\le r\le4.
$$

The reported empirical values are treated as rounded to the final displayed place. [check.py](check.py) propagates closed half-unit intervals by exact rational arithmetic. Each interval for a sum has width below $10^{-12}$ and contains the indicated integer. The code also converts the integers back to the display intervals, comparing squared quantities where necessary. This is a check under the specified rounding convention. It does not certify how Maple rounds intermediate calculations.

| Batch | $S_0$ | $S_1$ | $S_2$ | $S_3$ | $S_4$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| A | 200 | 20 | 1092 | 674 | 19848 |
| B | 200 | −5 | 1055 | 67 | 16127 |

For A, $L=X$. For B, $L=-X$. To put both on the same top-side scale reverse the odd signs in B only.

### Why fewer than six cannot work

Pad a putative set of at most five distinct readings to five different integers from −12 through 12. For each candidate $a$, let $P$ be the monic polynomial whose four roots are the other readings. The only possible count at $a$ is

$$
n_a=\frac{\sum_{j=0}^4 [x^j]P(x)\,S_j}{P(a)}.
$$

This number must be an integer and nonnegative. [FiveBins.lean](FiveBins.lean) and [Panels.lean](Panels.lean) rule out all 53,130 five-element sets, for each row. Here even three of the five divisibility and sign tests suffice.

Six do suffice. In these two lists the numbers before the arrows are $L$ for the measured side and the numbers after them are multiplicities.

- A uses −9→1, −3→39, −2→7, 0→112, 2→2, 4→39.
- B uses −7→2, −3→44, −1→30, 0→43, 1→51, 4→30.

Use a single tour in each bin. The six-bin descriptions are alternatives to the seven-tour construction below.

### Why the union needs seven

If there were only six words in total, each panel would have to use all six and their six top counts would be distinct. Fix a common six-bin set. Choose a bin $f$ farthest from zero, breaking ties by taking the positive one. Its count must lie between 1 and $\lfloor 19848/f^4\rfloor$ in either batch. Subtract its contribution and apply the five-bin calculation to the remaining nodes. [Pivots.lean](Pivots.lean) and [PoolBound.lean](PoolBound.lean) exclude all 177,100 candidate sets. The formal proof uses a separate pivot count for each batch.

Here are **seven tours** that work. Choose a single fixed word with K initial ones and all remaining bits zero for each row. Use the same words in both batches.

| K | Top | Bottom | A draws | B draws |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 33 | 41 | 29 | 30 |
| 10 | 35 | 39 | 7 | 4 |
| 11 | 36 | 38 | 9 | 41 |
| 12 | 37 | 37 | 98 | 51 |
| 13 | 38 | 36 | 12 | 10 |
| 14 | 39 | 35 | 26 | 52 |
| 17 | 42 | 32 | 19 | 12 |

The [second computation](supports.py) uses triangular elimination on falling products. For the six-bin case it finds exactly one feasible set for A and eight for B. Even the smallest union of two individually minimal sets has size eight. Using seven in each panel allows their union to shrink to seven. These finer counts are Python results.

### Why there are no holes

In one bin there are $\binom{24}K$ distinct tours. Every occupied bin in these constructions has more than enough for all its draws. Replace one duplicate by a previously unused word of the same weight. This adds exactly one tour and preserves the two measured distributions, even when the replaced word was used in both panels. Continue until every draw is distinct. The individual and pooled intervals follow using their respective starting witnesses. The [checker](check.py) constructs and measures all intermediate sizes.

## How many positions recover the law?

The full joint distribution of the two edge counts can be matched using just one word for each $K$ with mass $\binom{24}K/N$. Thus even an exact histogram can hide almost all tours.

Consider a stronger observer. They know that histogram **and separately** the joint distribution of the bits on every subset of 22 positions. They do not receive the count paired with the positions on the same draw. Consider this different word law, with the positions numbered 1 to 24.

$$
P(x)=\frac{1+(-1)^{K(x)}(x_1-x_{24})}{N}.
$$

All probabilities are 0, $1/N$ or $2/N$. Swapping the end bits preserves K and cancels the extra terms in pairs. For any 22 fixed bits the four completions have total mass $4/N$. Indeed, parity changes sign when either free bit changes, and $x_1-x_{24}$ is affine in the free bits. The mixed difference vanishes. Yet the word with just bit 1 set has probability zero, and the word with just bit 24 set has twice its fair probability. [Visibility.lean](Visibility.lean) verifies these statements.

**One more visible position suffices.** With each set of 23 fixed bits, the two completions must sum to $2/N$. The empty word has probability $1/N$ by the histogram. Flip any one bit, and the neighboring word must have probability $1/N$ too. Induction on the number of ones reaches every word.

**An additional bound by hand.** Among laws with the fair count histogram and all fair 22-position marginals, the largest total variation is $1/4$. To see this, set $G(x)=(-1)^K(NP(x)-1)$. Each two-dimensional face has mass $4/N$, so every mixed second difference of $G$ vanishes. Each first difference is therefore constant as the other bits vary, and $G$ is affine. The empty and full word probabilities force $G=\sum_i c_i x_i$ with $\sum_i c_i=0$. Complementation preserves parity because 24 is even and it negates $G$. Nonnegativity of both probabilities gives $|G|\le1$.

The sum $s$ of positive coefficients is at most one by testing the word with exactly those bits set. For $s>0$, $G/s$ is a convex combination of $x_i-x_j$ with weights $c_i(-c_j)/s^2$ over $c_i>0>c_j$. Each has mean absolute value $1/2$ under fair bits. Total variation is $\tfrac12\mathbb E_U |G| \le 1/4$ by the triangle inequality. The case $s=0$ is immediate. The displayed end-bit example attains the bound. This last optimality argument is separate from the Lean results.
