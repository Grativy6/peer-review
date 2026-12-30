# After Any Step

**Review 21 · [Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 30 December 2026 · AI-assisted mathematics and formalization**

[**Try the two controls**](https://grativy6.github.io/peer-review/yang-mills/after-any-step/explore.html) · [Twelve paired claims](PAIR.md) · [Proof map](MAP.md) · [Verification](VERIFY.md) · [Download the study](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/after-any-step.zip) · [Gallery](https://grativy6.github.io/peer-review/#after-any-step)

Can a fading signal keep a larger share of what it has left? Try moving the start of the observation window. Then keep the test energy fixed while adding more switches.

At a fixed even Wilson site, the lower bound from [One Floor for Every Round](https://github.com/Grativy6/peer-review/tree/fa25803a3454c549d80cdcfd13c468f10125998c/yang-mills/one-floor-for-every-round) follows one selected mixture through any additional delay, relative to its surviving energy. At fixed mesh we can also build tests of sufficient total squared size across all box volumes. **How much of the full signal those tests recover remains open.** The twelve paired Lean and Rocq proofs cover the scalar calculations. Lean also checks the Wilson arguments.

## 1. Pick your starting line

Take two prepared winners whose starting vectors span a plane at an even Wilson site. Choose **one** nonzero centered combination $v$ of their first block outputs. Keep the coefficients fixed. Write $T$ for the normalized Wilson transfer, choose a stride $a$ in heat ticks and put $P=T^a$.

Let $r_t=\|P^t v\|^2$ and $c=r_1/r_0$. At this site the earlier study provides a number $b>0$ independent of the list and the rounds. For all current positions $t$ and all extra delays $s$, legal measurements can be chosen with

$$
J_{t+s}\ \ge\ b\,r_{t+s}\ \ge\ b\,c^s r_t.
$$

The measurement plan may change. The signal does not switch winners. The old bound used site data, including the link count. Waiting does not turn it into a common number across boxes.

Injectivity gives $r_t>0$, and self-adjointness gives $r_{t+1}=\langle P^t v,P^{t+2}v\rangle$. Cauchy–Schwarz gives $r_{t+1}^2\le r_t r_{t+2}$. Therefore the next-step retention ratio never decreases. Multiply the successive inequalities. For stride zero the time statement is constant. For an ordinary single-tick clock the **absolute** reading must tend to zero for every plan sequence, since it is bounded by a constant times $r_t-r_{t+1}$ and $r_t$ decreases to a limit.

[Paired argument](PAIR.md) · [Wilson realization](Trajectory.lean) · [Winner theorem and absolute limit](Windows.lean)

## 2. A late observation can certify an earlier loss

Take a single-tick clock. A reading at tick $t$ of at least $d\,a_{\rm mesh}\,r_t$ forces

$$
\frac{r_1}{r_0}\le\frac{r_{t+1}}{r_t}
\le 1-\frac{d\,a_{\rm mesh}}{4(1+\mathrm e)^2}.
$$

This is useful in the opposite time direction. We can seek the decisive reading **at any tick after the original block**. Its delay may depend on the lattice and on both winning rounds. The same conditional spectral threshold $d/[16(1+\mathrm e)^2]$ follows with the earlier matching, vacuum, time and boost hypotheses. With the matching and vacuum hypotheses alone, failure of a common rate would force every such relative reading divided by mesh below each fixed positive threshold eventually, uniformly over all delays on that nested tail.

The order is one fixed $d>0$, arbitrarily late first rounds, arbitrarily late partners for each, and frequent sites for each such pair. A site can choose a combination, a delay and a legal plan. The statement about every delay in the contrary case reverses those quantifiers. [Backward credit](Delay.lean) · [Delayed criterion](Anywhere.lean) · [Failure alternative](Tail.lean)

## 3. Make the volume disappear from the size estimate

At fixed mesh let $\beta$ be the Wilson coupling and put $R=\exp(24\beta)$. For the actual vacuum density $w=\Omega^2$ and any one-link turn $h$, Lean gives

$$
w(hx)\le R\,w(x).
$$

The constant has no factor for the number of links. The previous whole-box maximum divided by the whole-box minimum might be much larger. For this bound, maximize $\Omega$ over one link with all other links held fixed. Apply the opposite-turn inequality at that maximum, with one turn returning to the original point. The other value cannot exceed the maximum. Cancel the strictly positive maximum and square. [Contrast](Contrast.lean)

Now represent the centered signal as $v=\Omega F$. Use the real or imaginary component with at least half the variance. Successively remove one link using weighted averaging over **all** links removed so far. Each new function is a least-squares approximation to the original component on the remaining coordinates, even when the vacuum is correlated.

At removal $j$, write $f_j$ for the function just before that step. Choose an admissible turn $h_j$. Use the test $u_j(x)=f_j(x)-f_j(h_jx)$. A later test ignores every link removed earlier, so one direction is protected for every pair. The test construction uses Room B's relaxed permission rule. It need not obey the stricter original symmetric rule.

Let $S=\sum_j\int w u_j^2\,d\nu$, with product Haar probability $\nu$. There exists one finite turn multiplier $n$ for the chosen mesh, independent of volume. Then we can arrange

$$
S\ge \alpha\|v\|^2,\qquad \alpha=\frac{1}{2R^2 n^2}.
$$

Here is where the count of links disappeared.

1. Average $w$ over rotations of the current link alone. The resulting local reference weight is invariant under these rotations and is within a factor $R$ of $w$ in either direction.
2. In that reference norm the displacement is subadditive. The earlier compact-group argument bounds the size of any turn by $n$ times the largest permitted displacement. Changing weights twice costs $R^2$ on the squared displacement.
3. A simple Haar average of the current function on that link is a permitted approximation after the removal. Its error is bounded by the largest one-link displacement. The true weighted projection can only do better. Thus the variance removed at this step is at most $R^2 n^2\int w u_j^2$.
4. The removed variances telescope. The last function is constant. The one-direction compatibility proof and the sum estimate use the very same rows.

[Local turn bound](LocalBudget.lean) · [Projection](Remove.lean) · [Assembly](Build.lean) · [All volumes](Box.lean)

## 4. What does the instrument actually hear?

A test can have a large squared norm but read a small signed response. For the chosen component $F_c$ put

$$
C=\sum_j\int w u_j\,[F_c(x)-F_c(h_jx)]\,d\nu,\qquad D=S-C.
$$

The identity in [Drift](Drift.lean) gives each row's contribution to $D$ as the pairing with the **shifted residual** $F_c(h_jx)-f_j(h_jx)$. The corresponding unshifted residual contributes exactly zero by the projection property. The shift need not preserve the conditional vacuum law.

The actual second-moment reading $J$ of the published instrument satisfies, for all real $k$,

$$
J\ge 2kC-k^2 R S,\qquad (D-S)^2\le R S J.
$$

Consequently, whenever $|C|\ge\theta S$ with $\theta>0$,

$$
J\ge\frac{\theta^2}{R}S\ge\frac{\theta^2}{2R^3 n^2}\|v\|^2.
$$

**This is conditional on agreement.** The construction of the large tests is unconditional within the finite Wilson family. The lower bound for the full reading needs that extra statement.

[All boxes](Growing.lean) combines the two questions. At fixed depth, one $\alpha>0$ works across all volumes on even sites. For each nonflat winner pair choose one centered endpoint combination. At **every** delay, for its evolved vector $y$, construct a legal plan with $S\ge\alpha\|y\|^2$. If its actual reading falls below $\theta^2\alpha\|y\|^2/R$, then

$$
\left|\frac{D}{S}-1\right|<\theta.
$$

If the normalized readings of these plans vanish as the box grows at that depth, the shifted residual must cancel almost exactly the entire test energy. That is a specific obstruction we can now try to bound. [Alignment](Alignment.lean) · [Two proof systems](PAIR.md)

## Unresolved

We have not shown that a uniform positive fraction of the signed signal survives on the selected slow planes. The delay theorem lets us search for a good tick separately at each successful site. Even a positive alignment result for each fixed depth would still have to control its constants against the mesh as $\beta$ changes. The theorem does not settle the physical Yang–Mills mass gap.
