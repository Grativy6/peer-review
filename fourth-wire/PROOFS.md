# Proofs for the fourth wire

[Review](README.md) · [Experiment](https://grativy6.github.io/peer-review/fourth-wire/explore.html) · [Sources and replay](VERIFY.md)

Write $A,B,C$ for the three copy-error bits relative to a common correct bit $U$. The voter flip $V$ equals one when the final output differs from the majority of the raw copies. All four are binary. A trial fails when exactly one of the following happens.

* At least two copies are wrong.
* The voter flips.

This is an exclusive OR. It follows by inspecting the two values of $U$, since complementing all three inputs complements the majority. [Voter.truth](Majority.lean).

## Two decks

Make one card per occurrence. Each entry in the table counts **one particular pattern** of the first three bits, so repeat the middle rows three times. For example, the row with two copy faults includes 110, 101 and 011 separately.

| Number of copy faults | Patterns | A, no flip | A, flip | B, no flip | B, flip |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 47 | 7 | 48 | 6 |
| 1 | 3 | 16 | 2 | 15 | 3 |
| 2 | 3 | 5 | 1 | 6 | 0 |
| 3 | 1 | 2 | 0 | 1 | 1 |

Each deck totals 128. The error counts are $7+3(2)+3(5)+2=30$ and $6+3(3)+3(6)+1=34$.

From A to B, add one card to each even-parity pattern of the four bits and remove one from each odd pattern. Hide any one bit. The two counts you add have opposite changes, so the entire histogram stays fixed. One quarter of the way from A to B, the mass at each pattern with $k$ copy faults and flip $v$ is exactly

$$
(1/4)^k(3/4)^{3-k}(1/8)^v(7/8)^{1-v}.
$$

Thus every three-flag table is a product table. These are **separate marginals**. Linked records carrying trial identifiers could recover the fourth bit.

## The guarantee

Under mutual independence, the probability of a wrong majority is $xy+xz+yz-2xyz$ for copy rates $x,y,z$. Sum the three pair events and remove the two extra counts for three faults. The slope in $x$ is $y(1-z)+z(1-y)\ge0$, and likewise in the other variables. With independent voter noise $e\le1/2$, the final error is increasing in the weak sense in the majority error. Thus replacing three upper bounds by a common upper bound $p$ gives von Neumann’s bound. With three equal rates it gives equality.

Write $F=e+(1-2e)(3p^2-2p^3)$. Then

$$
p-F=(1-2p)\big[(1-2e)p(1-p)-e\big].
$$

For $0\le e\le1/2$ there is some $0\le p<1/2$ with strict improvement exactly when $e<1/6$. Indeed, $p(1-p)$ approaches $1/4$ from below as $p$ approaches $1/2$. The [Lean proof](Majority.lean) uses the explicit witness $p=(1+6e)/4$. This concerns one step.

Now retain **every three-flag product table**. Fix the rates at $p,p,p,e$. Compare the 16 joint probabilities to the fully independent law. Across each edge of the four-dimensional cube the differences must sum to zero. Starting at 1111 and changing one bit at a time reaches every vertex. Thus every even pattern gains the same signed amount $d$ and every odd pattern loses $d$. Conversely this preserves all four marginals and total mass. This is the four-event instance of [Natarajan, Ramachandra and Tan, Lemma 3 and Corollary 4](https://arxiv.org/pdf/2211.01596v1#page=3). [Faces.lean](Faces.lean) proves the comparison for any reference table.

Put $t=P(1111)=p^3e+d$. Assume $0\le e\le p\le1/2$. The least even mass in the product law is $p^3e$. The least odd mass is $p^2(1-p)e$, attained for example at 0111. Flipping a copy flag from one to zero incurs the smallest increase among the four possible single changes from 1111, since $e\le p$. Multiple changes can only increase the product. This comparison needs no division, so it includes zero rates.

Nonnegativity is therefore equivalent to $0\le t\le p^2e$. Among the eight losing patterns, six have even parity and two have odd parity. Consequently

$$
R=F+4(t-p^3e),\qquad
R_{\max}=e+(3-2e)p^2-2p^3.
$$

Both endpoints are attainable. Strict improvement for every compatible law is equivalent to

$$
e(1-2p^2)<p(1-p)(1-2p).
$$

At $p=1/4$ this gives $e<3/28$, compared with $e<3/22$ for full independence. Equality only ties a single copy at the corresponding boundary. [Bounds.lean](Bounds.lean).

At $p=1/4,e=1/8$ write $x=128t$. The entire family is the mixture with weight $x$ on B, $0\le x\le1$. Risk is $(30+4x)/128$. Only $x=0,1$ allow integer counts on 128 cards. One additional calibrated frequency, the all-four event, recovers the law. Counting simultaneous wrong majority and voter flip also recovers risk directly by inclusion and exclusion. [Decks.lean](Decks.lean).

## What the recorder sees

The recorder retains a histogram of $X,Y,Z,Q$, the three raw copies and final output. It has no intended bit on an individual row. The voter flip is known from the row as $V=Q\mathbin{\oplus}\mathrm{maj}(X,Y,Z)$. For $U=0$ the copy flags are $X,Y,Z$. For $U=1$ all three are complemented. That flips the parity of the four faults while keeping $V$ fixed.

Suppose $U$ is one with known probability $b$ independently of the faults. A perturbation by $d$ changes each raw row by $+(1-2b)d$ or $-(1-2b)d$. At $b=1/2$ the entire histogram is unchanged. For $b\ne1/2$ every nonzero perturbation changes it. [Readout.lean](Readout.lean).

## The best counter

Set $S=1$ when the three copies split, $S=0$ when unanimous. The exclusive OR of the three raw copies with their majority equals $S$. Thus the positive-sign rows in the preceding formula are exactly those with $Q=S$. Call their indicator **Match**.

Allow any function $f(X,Y,Z,Q)$ with values between zero and one. Its change in mean is $(1-2b)d$ times

$$
\sum_{X,Y,Z}\big(f(X,Y,Z,S)-f(X,Y,Z,1-S)\big).
$$

The absolute sum is at most eight. Equality forces all eight differences to be $+1$ or all eight to be $-1$. This leaves precisely Match and its complement. When the common factor vanishes, every rule ties. Counting output ones gives six positive terms and two negative terms, hence a coefficient of four. [Counter.lean](Counter.lean).

For our decks the Match rate at $b=1/4$ equals $(66+4x)/128$. Subtract $36/128$ to obtain risk. This optimality concerns absolute differences of population means for one bounded statistic. It makes no claim about sampling variance or optimal hypothesis tests.

## One mix can always fail

Allow two different conditional laws. Use weight $x$ on B when $U=0$ and $y$ on B when $U=1$. Preserve these two laws as we change the test mix. Every conditional three-flag table still agrees with the independent reference.

Relative to $x=y=0$, each raw row changes by plus or minus $((1-b)x-by)/128$. The target is the error on an equally weighted job, $(30+2(x+y))/128$. For **each** choice of a single $b$ between zero and one, consider the following two machines.

| Machine | $x$ | $y$ | Balanced errors per 128 |
| --- | ---: | ---: | ---: |
| A | $(1-b)/2$ | $b/2$ | 31 |
| B | $(1+b)/2$ | $1-b/2$ | 33 |

The changes in $x,y$ are $b,1-b$. They cancel in every raw row at the chosen mix. Thus even the complete histogram and the calibrated three-flag tables cannot uniformly decide whether the balanced error is below $1/4$. This is a pair for each setting. The experiment fixes the pair for $b=1/4$, then keeps it fixed. [Mixes.lean](Mixes.lean).

## Two mixes settle it

Let $r_0,r_1$ be conditional failure probabilities, stable across both settings. The probability $O_b$ of output one is $(1-b)r_0+b(1-r_1)$. Subtracting two such equations gives the balanced risk

$$
\frac{r_0+r_1}{2}=\frac12+\frac{O_b-O_c}{2(c-b)},\qquad b\ne c.
$$

This requires no triple checks. For the checked family, the Match rate is $M_b=2O_b+(1-18b)/16$. So at $b=1/4,c=3/4$ the same risk equals $7/32+(M_b-M_c)/2$. The two Match rates even determine both conditional fault tables. [Control.lean](Control.lean) · [Mixes.lean](Mixes.lean).

If each output-one rate is estimated within $\epsilon$, the displayed calculation gives an error bound of $\epsilon/|c-b|$. Close settings amplify measurement error. If the conditional behavior changes between settings, the two observations no longer describe the same pair of rates.
