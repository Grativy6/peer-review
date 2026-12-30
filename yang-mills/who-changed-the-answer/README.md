# Who Changed the Answer?

**Review 21 · [Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 30 December 2026 · AI-assisted mathematics and formalization**

[**Try the crowd**](https://grativy6.github.io/peer-review/yang-mills/who-changed-the-answer/explore.html) · [44 paired claims](PAIR.md) · [Wilson proof map](MAP.md) · [Verification](VERIFY.md) · [Download the study](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/who-changed-the-answer.zip) · [Gallery](https://grativy6.github.io/peer-review/#who-changed-the-answer)

Can a growing box keep cancelling the signal forever? In a [model of noisy reports](Steps.lean), a signal can survive almost unchanged while the normalized response becomes arbitrarily small at every delay. The [paired Lean and Rocq proofs](PAIR.md) cover that model and the general row estimates.

On the [actual Wilson family](Always.lean), Lean shows that a suitable plan can prevent complete silence in each finite box. Whether the protected readings retain a fixed positive share as the box grows remains open. The [additional model comparison](Boundary.md) is a hand argument. This study follows [After Any Step](https://github.com/Grativy6/peer-review/tree/62d32d20b1a98e30c4de99da0530d433badfac15/yang-mills/after-any-step).

## Start with a crowd

[Move the slider to 128](https://grativy6.github.io/peer-review/yang-mills/who-changed-the-answer/explore.html) and try the closest split. Flipping just one report can push a 50% posterior down to about 5.88%. Now try a typical majority. How often will a single report matter?

A fair hidden sign generates $n$ independent reports conditional on that sign. Each is correct with probability $4/5$. At a history with $k$ positive reports write $u=4^k$, $v=4^{n-k}$ and set

$$
w=(u+v)/2,\quad \mu=w/5^n,\quad f=(u-v)/(u+v).
$$

The signal $f$ is the posterior mean of the hidden sign. It is centered. Multiplicity matters, so every history remains in the list even when its likelihood pair repeats. Put $E=\mathbb E_\mu f^2$. The missing part of the energy at each history is

$$
w(1-f^2)=\frac{2uv}{u+v}\le\sqrt{uv}=2^n.
$$

There are $2^n$ histories. Thus $1-(4/5)^n\le E<1$. The mistaken conclusion would be that more energy makes each individual report easier to detect.

## Waiting cannot repair this example

One tick keeps the reports with probability one half. Otherwise it draws the sign from its posterior and resamples the reports conditional on the draw. This is a fixed rule for every crowd size. The [two conditional means](Twin.lean) of $f$ are $E$ and $-E$. Applying one tick therefore multiplies $f$ by $\lambda=(1+E)/2$. After any $t$ ticks its squared length is $\lambda^{2t} E$.

A single flip replaces $(u,v)$ by either $(u/4,4v)$ or $(4u,v/4)$. In both cases the squared change times the original weight is at most $16w(1-f^2)$. Let a reader choose any real test $a$ and receive the quadratic credit

$$
2a w\lambda^t(f-f') - q a^2,\qquad q\ge w/4.
$$

The usual normalized shifted price $(w+Cw')/(1+C)$ meets this requirement for $C\ge0$. Completing the square bounds the credit by $4\lambda^{2t}w(f-f')^2$. Sum over histories with the common denominator $5^n$ and allow $n$ readers. They may choose separate weights and either flip direction at every history. This larger class contains the legal single-report choices even if a reader is allowed the entire history. For $n\ge1$ the normalized total is at most

$$
\frac{64n(4/5)^n}{1-(4/5)^n}.
$$

The time factor cancels exactly. At 128 witnesses this bound is below $4\times10^{-9}$. The one-step length retention is greater than $1-10^{-12}$. Neither conclusion is based on enumerating $2^{128}$ cases.

**Quantifiers matter.** For every positive tolerance there is a size beyond which the one-step retention is within that tolerance of one and the normalized total is below the tolerance for every finite delay and every permitted bill. Taking a longer delay as the crowd grows does not help. For any one finite crowd $\lambda<1$, so absolute energy eventually decays. [Lean theorem](Steps.lean) · [Rocq theorem](Steps.v)

## What survives on the actual Wilson family

At a fixed mesh, choose any compatible even volume and two selected winners spanning a plane. The [new theorem](Always.lean) chooses one nonzero centered mixture of the first block outputs. Keep that mixture through every later heat tick. At each delay one can choose a legal one-direction plan having **both** of these properties.

- The combined squared sizes of its tests are bounded below by a fixed positive multiple of the energy still present. The multiple is independent of volume at that mesh.
- At least one row has strictly positive size and exact signed agreement. Both properties hold on the same plan.

The second assertion is stronger than finding a separate single-link experiment. Start with a link that actually changes a real component of positive variance. Reserve it before removing any coordinates. Its test is the exact change in the full component. The best weighted projection that removes this link cannot already equal the original function. Its squared error is positive because the vacuum density is strictly positive and Haar measure charges nonempty open sets. The local turn bound then gives a strictly positive row. Eliminate the remaining links while requiring every later test to ignore that first turn. This preserves compatibility and the telescoping variance estimate. [Reservation](First.lean) · [Wilson specialization](Clear.lean)

The protected link may change with volume, pair or delay. Its positive size might become an arbitrarily small part of the plan.

## What would cancellation have to do?

The old test used a signed total. A row with a large negative correlation is still useful. We now choose a separate multiplier for each row, with either sign. Let $c_j$ be its correlation and $q_j$ the actual quadratic cost of its test, including the shifted vacuum weight. Let $J$ be the published price-weighted second-moment statistic. For every $\theta>0$,

$$
\boxed{\theta^2\sum_{|c_j|\ge\theta q_j}q_j\le J.}
$$

The cost has no worst-case density multiplier in this inequality. It is the integral of the squared test against $(w+\mathrm e\,w\circ h_j^{-1})/(1+\mathrm e)$. The total cost is at least the sum of squared test sizes divided by $1+\mathrm e$. Each successful row can take the sign of its own correlation and collect at least $\theta^2q_j$. The readings from two different rows cannot erase each other in this bound.

Consequently, for the large plans constructed above, if normalized response goes to zero uniformly over delays as volume grows at fixed mesh, then for every fixed threshold the **fraction of test cost** on rows meeting it must also go to zero uniformly over delays. Counting rows equally would give a different statement. [Scalar implication in Lean](Shares.lean) · [Rocq](Shares.v) · [Wilson cost](ActualCost.lean) · [Volume statement](BoxPrice.lean)

## Unresolved

To get the common physical rate it suffices to capture order $a_{\rm mesh}\|y\|^2$ in the boxed expression on sufficiently many selected slow pairs and sites. Both the threshold and the observation delay can depend on the witness. [Thresholds.lean](Thresholds.lean) carries this to the earlier conditional implication. The hidden-sign example has a different transition law. The [additional hand example](Boundary.md) also changes the temporal coupling. Neither is a counterexample to the physical Yang–Mills claim.
