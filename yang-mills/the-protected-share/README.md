# The Protected Share

**Review 21 · [Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 30 December 2026 · AI-assisted mathematics and formalization**

[**Try the crowd**](https://grativy6.github.io/peer-review/yang-mills/the-protected-share/explore.html) · [Lean and Rocq](PAIR.md) · [Wilson proof map](MAP.md) · [Reproduce](VERIFY.md) · [Proof ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/the-protected-share.zip) · [Gallery](https://grativy6.github.io/peer-review/#the-protected-share)

This continues [Who Changed the Answer?](https://github.com/Grativy6/peer-review/tree/c7dafa6ad71c99f194fabc96bc05cb0295b23c6d/yang-mills/who-changed-the-answer). A protected reading reproduces the change caused by one flip. The goal in [review 21](https://github.com/Grativy6/peer-review/tree/c7dafa6ad71c99f194fabc96bc05cb0295b23c6d/yang-mills) is a common physical decay rate for a family of signals. Here we test how much information one way of measuring them can retain.

**If you catch exactly what changed the answer, how much of the answer did you catch?**

In a crowd of 16 noisy witnesses, the first reader gets the change exactly right. It carries about **0.330%** of the pool. Keep every reader whose absolute correlation reaches half its own squared size and you get three readers with about **1.305%** between them. Select 16 reports and drag the delay slider. The readings get fainter together. Waiting cannot repair their shares.

The two mathematical answers have different scopes.

* In this noisy crowd, **even the entire qualifying group can lose its share** at every fixed positive agreement threshold. Lean and Rocq check the limit uniformly over all finite delays.
* On the Wilson box, **one maximally strong protected reading has a uniform share exactly when erasing one well-chosen link leaves a uniform relative prediction error**, at fixed refinement depth. Lean checks the Wilson construction. Both provers check the numerical comparison. The collective estimate also allows a shrinking target as the grid gets finer.

In the experiment, “energy” means the squared norm of the signal. Watch the bottom display when you move time forward. A share compares a part with a whole measured at the same time. The bottom display compares that whole with its own starting value. The spectral gap concerns the rate of decay in physical time.

## A reader can be perfectly right about very little

A hidden fair sign generates independent reports conditional on that sign. Each is right four times in five. With $k$ pluses in $m$ reports, set $u=4^k$ and $v=4^{m-k}$. A particular history has probability $(u+v)/(2\cdot5^m)$ and the posterior mean is $f=(u-v)/(u+v)$.

Take the reports out of the room one by one. For each report, compare what the remaining crowd, including that report, would say before and after we flip it. Call this prediction of change $g_j$. Compare it with the change $\delta_j$ in the original full crowd. Average under the original law. Define

$$s_j=\mathbb E g_j^2,\qquad c_j=\mathbb E(g_j\delta_j),\qquad S=\sum_j s_j.$$

The first reader sees everything, so $g_1=\delta_1$ and $c_1=s_1$. Its size is strictly positive. But when many witnesses already agree, flipping one rarely moves the answer. At the other end, the last reader sees one sign. Its two posterior means are $3/5$ and $-3/5$. Its predicted change always has magnitude $6/5$, even when the full crowd barely moves.

Write $m=n+1$. Pair each history of the other $n$ signs with the two possible values of the tested sign. Their likelihood pairs are $(4u,v)$ and $(u,4v)$. Multiply the squared difference of their means by their combined probability, then sum. [Guard](Guard.lean) bounds this sum by sixteen times the remaining posterior uncertainty. [GuardAnchor](GuardAnchor.lean) sums out the other reports for the last reader. At zero delay,

$$0<s_1\le16(4/5)^m,\qquad S\ge s_m=36/25.$$

Under the preceding study's lazy transition, the posterior is an eigenfunction. The prediction and the true change acquire the same multiplier at delay $t$. Both squared sizes acquire the same positive factor $\mathrm{rate}(m)^{2t}$. The ratio is unchanged.

### Keep every good reader

Fix $\eta>0$. Keep rows with $|c_j|\ge\eta s_j$. For each such row choose $k_j$ to be $\eta$ or $-\eta$ according to the sign of $c_j$. Then

$$2 k_j c_j-k_j^2s_j\ \ge\ \eta^2s_j.$$

This gives a legal test in the earlier crowd theorem, even if each reader uses its own weight at every history. Put zero in any discarded slot. The earlier upper bound on the sum of these tests vanishes relative to delayed signal energy, and that energy is at most the delayed last-reader size. Consequently

$$\sup_{t\in\mathbb N}\frac{\sum_{j:\,|c_j|\ge\eta s_j}s_j}{S}\longrightarrow 0\qquad(m\to\infty).$$

[Lean](GuardChoir.lean) · [Rocq](GuardChoir.v). Both proofs allow any stack of $m$ qualifying rows and any denominator at least the delayed last-reader size. Identifying the interactive elimination order with this class uses the conditional mean formula above. The web experiment computes that order directly. It displays ordinary squared sizes. Wilson's shifted costs enter separately below.

## A question the Wilson box can answer

Take a winner plane of positive initial area on an admissible even box in the earlier SU(2) family. At fixed depth we select a starting combination once for that plane and follow it for every finite delay. At each delay take a real or imaginary component $F$ of the representative with weighted variance $M$ at least half the endpoint energy $E$. The probability weight is the squared vacuum wave against product Haar measure. The component, link and plan can change with the delay.

Here a row is a real test $g_j$ for the change $\delta_j=F(X)-F(h_jX)$ under a permitted rotation $h_j$ of link $j$. Again $s_j$ is the mean square of the test, $S$ their sum and $c_j$ the mean product of test and change, now under the vacuum density $w$. Its shifted cost $q_j$ uses the mean square against $(w+\mathrm e\,w\circ h_j^{-1})/(1+\mathrm e)$ instead. See [the preceding cost test](https://github.com/Grativy6/peer-review/blob/c7dafa6ad71c99f194fabc96bc05cb0295b23c6d/yang-mills/who-changed-the-answer/README.md#what-would-cancellation-have-to-do). We use **ordinary squared size** in this study’s agreement threshold. Keeping the two weights separate lets us estimate the cost of a small turn.

1. **Turn one link.** Let $D$ be the largest weighted mean square of $F(X)-F(h_jX)$ over links and allowed turns. The square of the difference between a scaled test and the actual change is nonnegative. Thus $2kc_j-k^2s_j\le D$ for all real $k$. An exact row with $c_j=s_j$ has $s_j\le D$. A compatible ordered plan attains $D$ on its first row.
2. **Erase one link.** For each link $j$, let $U_j$ be the smallest weighted squared error in predicting $F$ by a continuous function ignoring that link. Weighted averaging over its orbit attains the minimum. Let $U=\max_j U_j$. A predictor that ignores the link has the same value on both sides of a turn. Subtract it on both sides, square, then integrate. Conversely, decompose arbitrary turns into allowed small ones and average. These two arguments give $D\le H U$ and $U\le K D$.
3. **Price the whole plan.** Write $R=\exp(24\beta)$, $K=R^2 b^2$, $H=2(1+R)$ and $L=(1+e)R$, with $b$ a common positive bound on the number of small turns at this depth. The plan satisfies $M\le K S$ and $S\le H M$. The upper bound follows by charging each turn to its loss in the successive weighted projections. Those losses telescope. Each shifted cost lies between $s_j/(1+e)$ and $R s_j$. For the protected first row's share $P$ of total **cost**, we get

$$\frac{D}{HLE}\le P\le 2KL\frac{D}{E}.$$

At fixed depth all constants work across volumes. Thus on any supplied sequence of these readings, $P$ has an eventual positive floor uniform over delays **if and only if** $U/E$ does. The row maximizes squared change. The theorem does not optimize its fraction of cost over all plans. [Construction](Endpoint.lean) · [Prediction error](Erase.lean) · [Equivalence](Criterion.lean).

## What a whole group needs to earn

For the collective question a single link can be too small. Every qualifying subset $I$ obeys $\theta^2\sum_{j\in I}s_j\le H\sum_{j\in I}U_j$. For a compatible plan, write $J$ for the pooled Wilson response. Each row contributes at least $2z c_j-z^2 q_j$ for every real $z$. Taking $z$ with the sign of $c_j$ and magnitude $\theta/R_k$ on qualifying rows and zero elsewhere gives the following bound once $q_j\le R_k s_j$. It holds for any integer $k\ge1$.

$$\theta^2\sum_{|c_j|\ge\theta s_j}s_j\le R_k J,\qquad R_k=\exp(24\beta/k+k-1).$$

Why can we divide the large exponent by $k$? Follow the same small turn repeatedly. The log weights $a_i$ obey $2a_{i+1}\le 2+a_i+a_{i+2}$. Each successive slope can drop by at most two. Summing gives $k(a_1-a_0)\le a_k-a_0+k(k-1)$. The full variation costs at most $24\beta$. This controls the very first step.

With the stated physical running, mesh $A/2^\ell$ and any $1/2<\rho<1$, one fixed $k$ makes $\mathrm{mesh}\,R_k\le\rho^\ell$ eventually in depth, uniformly over volumes. Thus it would suffice to find one $d>0$ and, on the original frequent late pairs and resolutions, a permitted witness satisfying

$$\theta^2\sum_{|c_j|\ge\theta s_j}s_j\ge d\,\rho^\ell E.$$

For example **$(3/4)^\ell$ is allowed**. At each site we may choose the combination, delay, component, plan and nonnegative threshold. The [order of limits](https://github.com/Grativy6/peer-review/tree/c7dafa6ad71c99f194fabc96bc05cb0295b23c6d/yang-mills/after-any-step#2-a-late-observation-can-certify-an-earlier-loss) matters. Arbitrarily late first rounds must admit arbitrarily late second rounds, with arbitrarily fine grids admitting arbitrarily large successful volumes. The [Lean statement](Narrow.lean) keeps the matching, vacuum, totality, clock and boost assumptions visible where used. It also gives the obstruction if no common rate exists. The threshold is sufficient, and a different collective argument could succeed even when a single-link share vanishes.

## Unresolved

Does the actual weak-coupling Wilson family supply that much aligned squared change on the required sites? The crowd rules out relying on agreement and survival alone. Its reports are a separate stochastic model. We have neither a Wilson counterexample nor a proof of the required physical lower bound.
