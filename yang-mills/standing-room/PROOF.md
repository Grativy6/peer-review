# One rate or room for arbitrarily many slow directions

[Overview](README.md) · [Order of limits](SPECK.md) · [Verification](VERIFY.md)

## 1. The claim under review

Use the stationary SU(2) family of [The Long Clock](https://github.com/Grativy6/peer-review/tree/526c85b87307d688a2ca80aaac8bc7a820436ec5/yang-mills/the-long-clock), [The Last Signal](https://github.com/Grativy6/peer-review/tree/526c85b87307d688a2ca80aaac8bc7a820436ec5/yang-mills/last-signal) and [Both Turns](https://github.com/Grativy6/peer-review/tree/526c85b87307d688a2ca80aaac8bc7a820436ec5/yang-mills/both-turns). A site $i=(d,v)$ has spacing $a_i=A/2^d$, spatial side $(v+2)2^d$ and positive transfer $T_i$. A statement holds eventually at sites if for every sufficiently large $d$, it holds for every sufficiently large $v$ at that depth. It holds frequently if arbitrarily large depths each have arbitrarily large successful volumes.

The continuum data are a nonnegative self-adjoint generator $D$, a unit vacuum $\Omega$ in the kernel and nonzero centered $x_j$ whose complex span is dense in $\Omega^\perp$. For the escape and packing arguments assume $\ker D=\mathbb C\Omega$. For each fixed label supply Wilson vectors $z_{j,i}$ whose diagonal returns at rounded positive time one converge to a finite value and whose returns at every positive even integer $s$ converge to

$$
F_j(s)=\operatorname{Re}\langle x_j,e^{-sD}x_j\rangle .
$$

These are hypotheses. The proof below needs no convergence of mixed inner products of different labels and no common convergence speed. The physical construction and field identification remain separate. Compare [the source paper, L1 and U.249](https://arxiv.org/pdf/2612.30552v1#page=526). Its L1 requires more than the diagonal inputs used here.

Put $k_i=\lceil1/a_i\rceil$, $P_{i,b}=T_i^{b k_i}$. The contest compares scores $C_{j,i}(2(n+1)k_i)/(1+C_{j,i}(2k_i))$ where $C_{j,i}(l)=\operatorname{Re}\langle z_{j,i},T_i^l z_{j,i}\rangle$. Start with label zero. At round $n+1$ challenge the incumbent with the first coordinate of Lean's `Nat.unpair n`. Compare both at that age, retaining the larger score and breaking ties for the incumbent. Prepare the winner for $(n+2)k_i$ ticks to get $Y_{i,n}$ at round $n$.

For any sector vector $u$ let

$$
J_i(u)=\|J_0u-J_1u\|^2=2(\|u\|^2-\operatorname{Re}\langle u,T_i u\rangle)
$$

using stationary path insertions at two neighboring time slices. This is a mean square under the actual law. The question is

$$
\exists t>0,\quad\forall n,\quad\text{eventually at sites }i,\quad
0<t a_i\|Y_{i,n}\|^2\le J_i(Y_{i,n}).
$$

[common_iff](AnyRound.lean#L50) proves that this is equivalent to a single $m>0$ below every [finite roster rate](https://github.com/Grativy6/peer-review/tree/526c85b87307d688a2ca80aaac8bc7a820436ec5/yang-mills/both-turns/WINDOW.md). By the earlier spectral argument this is equivalent to a continuum spectral gap on the stated sector. The two rates here need not be numerically identical.

## 2. If a rate fails, late winners barely change

Suppose no common positive rate exists. Fix any $0<p<1$, an integer $b\ge1$ and a tolerance $\epsilon>0$. Write $p=e^{-2m}$ for the relevant test. The [earlier uniform failure theorem](https://github.com/Grativy6/peer-review/tree/526c85b87307d688a2ca80aaac8bc7a820436ec5/yang-mills/last-signal/MovingTarget.lean) supplies a single threshold round after which every winner on every sufficiently late site fails the score cap. A single fixed label exceeding a strict threshold at one fixed age transmits the failure across sites. Log-convexity of the discrete returns then keeps it in force.

Hold each such winning label fixed during the follow-up. Log-convexity also implies

$$
\|P_{i,b}Y_{i,n}\|^2\ge p^b\|Y_{i,n}\|^2.
$$

Positivity and contraction give $\|y-Py\|^2+\|Py\|^2\le\|y\|^2$. Taking $p$ close enough to one yields $\|Y-P_{i,b}Y\|<\epsilon\|Y\|$ for every sufficiently late winner simultaneously. They are nonzero there. [MoreTime](MoreTime.lean) · [AllLate](AllLate.lean)

## 3. A witness for a positive answer

For any reference $w$ and winner $y$ on one lattice, self-adjointness gives

$$
|\langle y,w\rangle|\le \|y-Py\|\|w\|+\|y\|\|Pw\|.
$$

Suppose for fixed $b,\epsilon>0$ one can frequently find arbitrarily late nonzero winners and nonzero references such that

$$
\frac{|\langle y,w\rangle|}{\|y\|\|w\|}
\ge\frac{\|P_{i,b}w\|}{\|w\|}+\epsilon.
$$

Here the site order means that for every minimum round there are frequent sites with some such round. The reference may change with the site and winner. Then every $m>0$ with $1-\epsilon^2<e^{-2mb}$ works. In particular $2mb<\epsilon^2$ suffices. This uses a measured margin, without a supplied decay exponent for the reference. [Overlaps](Overlaps.lean) · [one_rate](AllLate.lean)

A fixed old round uses only finitely many possible labels. The authors' `heat_limit` and uniqueness of the vacuum ensure each centered label cools to zero at large time. First choose the waiting time for this finite roster. Then use its positive-time matching. Thus a fixed positive overlap with any member of a fixed finite bank of old winners on arbitrarily late successful sites suffices for **some** common rate. We can even realign the old winner by a contraction commuting with the transfer, chosen after seeing both winners. The theorem allows any such map. It does not assert that a particular alignment exists.

Conversely, if no common rate exists, every sufficiently late winner has arbitrarily small normalized overlap with that whole bank on all sufficiently fine, large sites, even under these realignments. Absence of a recurring overlap alone cannot rule out a gap. [OldSignals](OldSignals.lean)

## 4. From weak escape to a whole slow space

Fix the desired group size $r\ge1$, minimum round, wait $b$ and small tolerances. Pick one late round. Having picked finitely many rounds, use their maximum as the end of the old bank in the escape theorem. Choose the next round beyond the resulting threshold. Intersect only finitely many eventual-site statements. This freezes the same $r$ round numbers before either lattice limit. The actual winning labels can vary.

Take $c=1/(2r)$. Write $y_j$ for these winners at a site. We can force every pair to satisfy $|\langle y_i,y_j\rangle|<c\|y_i\|\|y_j\|$. For $v=\sum a_j y_j$, take the inner product with the winner having largest $\|a_j y_j\|$. The other terms cost at most half that largest size after dividing by the chosen norm. Hence

$$
\max_j |a_j|\|y_j\|\le 2\|v\|.
$$

This proves linear independence and controls cancellation. If each vector has relative wait displacement below $c\epsilon$, every combination moves by at most $\epsilon\|v\|$. For the one-tick statement use the linear map $J_0-J_1$. Failure at rate $c^2 t/2$ bounds the squared movement of each late winner by $c^2 t a_i\|y_j\|^2$. Applying the same coefficient bound gives

$$
\forall v\in\operatorname{span}\{y_j\},\qquad
J_i(v)\le t a_i\|v\|^2,\qquad
\|v-P_{i,b}v\|\le\epsilon\|v\|.
$$

Both conclusions hold on the same frozen list and the same sites. The one-tick bound is proved directly, avoiding division of an uncontrolled approximation error by the shrinking mesh. [Seats](Seats.lean) · [SlowSpan](SlowSpan.lean) · [OneTickSpace](OneTickSpace.lean) · [many_slow](AnyRound.lean#L76)

For $r$ linear sensors take $r+2$ independent winners. Add the vacuum inner product as one more channel. Rank forces a nonzero vector in their span with zero values on all $r+1$ channels. It obeys both bounds above. Its record agrees exactly with zero for these observations. Additional nonlinear observations, such as the squared norm, could distinguish it from zero. [Unseen](Unseen.lean)

## 5. One moving combination per group

Fix any positive group size and any minimum round. For every list of that many distinct rounds above the floor, require frequent sites with **one** nonzero combination $v$ satisfying $J_i(v)\ge d a_i\|v\|^2$ for a fixed $d>0$. The combination may depend on the list and site. This suffices by applying Section 4 at $t=d/2$. The converse uses a single member of the list. [one_per_group](AnyRound.lean#L99)

An alternative equivalent test asks for one integer $b$ such that for every list the inequality $\|v-P_{i,b}v\|\ge\|v\|/2$ is achieved frequently by some nonzero combination. The reverse direction chooses $b$ large using the spectral bound and then uses matching on one fixed round per list. [one_moves_iff](OneVoice.lean#L70)

For a sufficient purely spatial comparison, every combination has a continuous vacuum quotient $F_v$. If each fixed list frequently admits one nonzero combination and one allowed link turn $h$ with mean absolute spatial response squared at least $d a_i\|v\|^2$, the [Both Turns](https://github.com/Grativy6/peer-review/tree/526c85b87307d688a2ca80aaac8bc7a820436ec5/yang-mills/both-turns/PROOF.md) bound implies the one-tick test with constant $d/(1+\mathrm e)^2$. The turn radius in the defining representation is $1/\sqrt{3\beta_i}$. [SharedTurn](SharedTurn.lean)

## 6. When the numerical rate transfers

The previous section proves existence. To transfer a specified value despite cancellation, let $L=\sum |a_j|\|y_j\|$ before mixing and require $L>0$ and $J_i(v)\ge d a_i L^2$. One constituent must have $J_i(y_j)\ge d a_i\|y_j\|^2$ by the triangle inequality. Now **one list of late rounds on frequent sites per minimum age** suffices. Even its size may vary. This yields the rate $d/2$ for all rosters. Conversely if $m$ works for all rosters, every $0<d<2m$ passes this test using singleton lists. [BeforeMixing](BeforeMixing.lean) · [SharpPrice](SharpPrice.lean)

## Unresolved

The positive alternatives need a uniform estimate on the interacting Wilson family. The equivalences locate that obligation. They do not establish the required response, a physical continuum match or a Millennium Prize solution.
