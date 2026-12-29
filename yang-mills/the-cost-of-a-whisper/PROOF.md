# Two clocks and a fixed witness

[Overview](README.md) · [Physical estimate](HISTORY.md) · [Controls](CONTROLS.md) · [Coverage](VERIFY.md)

## 1. Which question is being asked?

Fix the physical unit of time. In the continuum let $S(t)=e^{-tH}$ with $H$ nonnegative and self-adjoint. Remove the vacuum. For a centered state $v$ put $C_v(t)=\mathrm{Re}\langle v,S(t)v\rangle$. The return at any positive time is $\|S(t/2)v\|^2$, strictly positive for $v\ne0$ by injectivity. It can still be tiny.

Three scales of time appear below. One lattice tick has duration $a_i\to0$. A measurement near one physical unit uses roughly $1/a_i$ ticks. A statement about a gap controls all positive times with one physical rate.

The two sampling contracts use different evidence.

- [Appendix U, (U.245)–(U.249) and (L1)](https://arxiv.org/pdf/2612.30552v1#page=526) compares paired words at strictly positive rational separations, rounding **up**. We use centered combinations at one and two after the continuum semigroup is supplied. Within a linear word model, matching the cross terms and vacuum terms gives those diagonal comparisons by expansion. The authors already use favorable cutoffs depending on the word in their low-energy condition (L2).
- The authors' [Lean revision 146](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), in PhysicalSamples and SampledThreshold, compares **all nonnegative integers**, including zero, rounding **down**. The zero reading controls the full norm. The different sampling choices matter for §4.

We work with sequences and the eventual order on natural numbers. The paper also discusses more general directed cutoff limits. The existence of the required physical comparison, the ordered continuum data and the field identification are external inputs.

## 2. A test at times one and two

Suppose the centered images of the test family are dense in the whole vacuum complement. Use a form-dense set of linear combinations. For a proposed $m>0$ put $b=e^{-m}$. Then

$$
\boxed{\text{gap at least }m \quad\Longleftrightarrow\quad
C_v(2)\le b\,C_v(1)\quad\text{on that family}.}
$$

Here a nonzero centered state is required for the full spectral conclusion. There are no divisions by a possibly zero return.

**Forward.** Apply the decay bound for half a unit of time to $S(1/2)v$ and square.

**Back.** Put $R=S(1)$. Then $\|Rv\|^2\le b\,\mathrm{Re}\langle v,Rv\rangle\le b\|v\|\|Rv\|$. This implies $\|Rv\|\le b\|v\|$, including the zero case, and hence $C_v(1)\le b C_v(0)$. This last quantity lives in the continuum. No lattice norm convergence at zero was used. The inequality extends by continuity to every centered vector. Iterate the half-step norm inequality on that invariant complement and use the release's sampled spectral theorem. [PositiveTimes](PositiveTimes.lean) and [PhysicalCap](PhysicalCap.lean) check this route to the actual continuum conclusion, including the nontrivial lower edge.

Checking basis vectors individually is unsafe. A positive two-dimensional return matrix with diagonal $1/2$ and off-diagonal $2/5$ has a direction with return $9/10$. At times one and two the individual basis ratios are $0.82$, yet the sum direction has ratio $0.90$. A span that is dense does not by itself give the diagonal inequalities on a dense set.

## 3. What must be checked on a lattice?

Let $T_i$ be the physical transfer of one fine step. Its positive powers come from the vacuum Hamiltonian. For a continuum test $x$, call its comparison vector $z_i(x)$ and choose a residual $y_i(x)$. The latter can be obtained by deleting a quiet part. Write

$$
B_i(t,w)=\operatorname{Re}\langle w,T_i^{\lceil t/a_i\rceil}w\rangle .
$$

Assume the two limits for $B_i(1,z_i)$ and $B_i(2,z_i)$ give the respective continuum returns on every test. Assume one continuum return at time one is positive. Require only $\|T_i(z_i-y_i)\|\to0$ for each fixed test. Taking $y_i=z_i$ is always a control.

For integer $n\ge2$, the square root of a return at tick $n$ is a norm after half the corresponding heat time. The triangle inequality bounds the change in that square root by $\|T_i(z_i-y_i)\|$. Indeed, after a tick on each side the remaining transfer is contractive. The second return of $y_i$ therefore has the same limit. This works even when the unheated comparison norms diverge.

The gap test becomes

$$
\forall x\in A,\quad\forall\epsilon>0,\quad
\text{for arbitrarily large }i,\qquad
B_i(2,y_i(x))\le b\,B_i(1,z_i(x))+\epsilon .
$$

Both sides must be tested on the same cutoff for that comparison. Different tests and tolerances may use different subsequences. This is equivalent because the two sides converge. If the proposed rate fails, **one fixed test and one fixed positive margin** violate the inequality on all sufficiently fine cutoffs. The same test need not refute every possible rate. See [Later.criterion and Later.failure](PositiveTimes.lean).

If zero-time convergence is supplied, the floor version needs only the original norm and the residual return at one time. [ResidualCriterion](ResidualCriterion.lean) and [WilsonCriterion](WilsonCriterion.lean) give this version with the release's actual Wilson torus and ordered quotient. The latter constructs the finite transfers and continuum generator separately. It leaves the comparison hypotheses explicit. [MatchingCost](MatchingCost.lean) also covers data from the [earlier finite matrix comparison](https://github.com/Grativy6/peer-review/blob/56c07eef3e0e68046b8005f3a4c09b05cabc8641/yang-mills/one-more-tick/MatrixSamples.lean).

Our contribution here is an alternative residual test. The one-time principle for an operator bound already appears, for example, in the authors' ReversePhysical and I34Physical. The new test changes where the comparisons are required. A finite lattice might have additional slow states absent from the matched data. We infer no uniform lower bound on every finite spectrum.

## 4. Can strength disappear in a shrinking interval?

Assume the floor comparison at every fixed nonnegative integer for one vector, with a genuine continuum heat orbit as limit. If $q_i$ is any nonnegative integer sequence with $a_i q_i\to0$, then

$$
\boxed{\ \|z_i-T_i^{q_i}z_i\|\longrightarrow0.\ }
$$

The number of ticks $q_i$ may diverge. The statement is pointwise in the chosen test. There is no uniformity over arbitrary changing vectors. [NoFlash](NoFlash.lean) proves this and [ResidualCriterion](ResidualCriterion.lean) inserts the centered continuum value.

**Why this works.** Write $U_i(t)$ for the interpolating heat flow. For $B=U_i(d)$, positivity and contractivity give $\|(1-B)x\|^2+\|Bx\|^2\le\|x\|^2$. Telescoping after $K$ steps shows

$$
K\|U_i(t)x-U_i(t+d)x\|^2\le\|x\|^2\qquad (Kd\le t).
$$

Thus bounded vectors have uniformly small errors from rounding away from time zero. This is the [lag estimate](LagBound.lean). The time-zero match gives bounded norms.

Now put $U=U_i(1)$, $D=1-U$. Telescoping $w-D^n w$ for $w=z_i-U_i(d)z_i$ and using commutation yields

$$
\|z_i-U_i(d)z_i\|\le\|D^n z_i\|+\frac{n\|z_i\|}{\sqrt K},\qquad Kd\le1 .
$$

The squared first term is the finite difference of order $2n$ at zero of the exact integer-time returns, with signs starting positive. It has a limit for each fixed $n$. The corresponding continuum term can be made arbitrarily small. Indeed $S(1)$ is self-adjoint and injective, hence has dense range. On $S(1)x$, telescoping for $1-S(1)$ bounds the squared norm after $n$ filters by $\|x\|^2/n$. Approximate the target by a vector in that range and use contraction. First choose $n$, then $K$, then take $i$ large. [FilterTail](FilterTail.lean), [FilterMoments](FilterMoments.lean) and [QuietCost](QuietCost.lean) contain the details. The finite filter may amplify reading errors. Absolute errors bounded by $\epsilon$ per exact-time moment allow up to $4^n\epsilon$ in its squared weight.

This also locates the physical part of any matched vector. For the orthogonal projection $P_C$ onto a subspace where $\|T_i x\|\le d_i\|x\|$,

$$
\|P_C z_i\|\le\|z_i-T_i z_i\|+d_i\|z_i\|.
$$

Pair with $P_C z_i$ and use self-adjointness. Whenever $d_i\to0$ the whole projected norm tends to zero. This gives a direction in which to look for the surviving signal. A bound on the compression $P_CT_iP_C$ alone is a different input.

## 5. A shorter experiment with a different measurement

To measure the missing term directly, choose a companion $w$ and use times $0,t,2t$. The middle term must compare the two signals. For the same self-adjoint heat flow $U$,

$$
D=\|z\|^2-2\operatorname{Re}\langle z,U(t)w\rangle+
\operatorname{Re}\langle w,U(2t)w\rangle=\|z-U(t)w\|^2 .
$$

Therefore, for $K\ge1$ and $Kd\le t$,

$$
\|z-U(d)z\|\le\sqrt D+\|w\|/\sqrt K .
$$

The first term comes from contraction of $I-U(d)$. The second comes from the lag estimate. This is an actionable upper bound at one resolution. A poor companion simply gives a weak certificate.

[Paired.three](ThreeReadings.lean) proves a limit version. For an injective self-adjoint one-unit continuum return $R$, suppose every prospective companion $x$ has lattice partners with matching norms, the mixed reading and its own doubled-time return. The lattice times are $t_i\to1$ and **exactly** $2t_i$. Use density of the range of $R$ to approximate the target by $Rx$. Fix the companion before refining the grid. This gives the shrinking-interval conclusion with three time settings. The precursor may be expensive and changes with the desired tolerance. Three scalar numbers from an arbitrary pair do not suffice.

This explains why the [finite counterexample](CONTROLS.md) can agree on every scheduled reading of one signal. It neither matches all integer readings for the same limiting pair nor supplies the required family of cross readings.
