# Keep the next frequency down

[Review 22](README.md) · [Inside the encounter](ENCOUNTER.md) · [Verification](CHECKS.md)

## What the authors actually measure

Use the **positive** Newtonian potential of [III, §2](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L380-L432). Write $R=|X|$, $d=1/R^2$, $b=(X_1-iX_2)d=u-iv$, $h=X_3d$ and $w=\beta/R$. Thus $d=|b|^2+h^2$. A point at radius $\rho$ and yaw $\theta$ in the equatorial plane sees, with $z=e^{i\theta}$,

$$
V=w(1-\rho(bz+\bar b z^{-1})+d\rho^2)^{-1/2}.
$$

A frequency counts how many cycles a contribution makes in one turn. At degree $m$, the fastest one comes from choosing $bz$ every time. Its coefficient is $c_m w b^m$, where $c_m=4^{-m}\binom{2m}{m}$. For $p$ sites the stripped readings are $M_m=\sum_i w_i b_i^m$. Constant potential and uniform acceleration can be removed since we use only degrees at least two.

[Paper III’s separation step](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L436-L481) uses $2p$ readings $M_2,\ldots,M_{2p+1}$ for known $p$, distinct nonzero nodes and positive masses. A direct check uses the Hankel matrix $(M_{i+j+2})_{0\le i,j<p}$. It factors as $V\operatorname{diag}(w_i b_i^2)V^\top$ for the ordinary Vandermonde matrix $V$. It is invertible over the complex numbers. Solve the recurrence with monic degree-$p$ polynomial, take its roots, and solve once more for the weights. This step is exact and can be poorly conditioned near coalescence.

## A whole circle of false twins

Use the sites $X=(R^2,0,\pm R\sqrt{1-R^2})$ and $\beta=R$ for $0<R\le1$. Each has distance $R$, $b=1$ and $w=1$. Put $T=X$ in the **straight test paths** $X+sT$ of §2. All have

$$
M_m(s)=(1+s)^{-m-1},\qquad s>-1 .
$$

Even the complete histories agree. This is a test of those observables. It makes no assertion that two full Newtonian trajectories agree. The paper [already discusses radial degeneracy](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L522-L546). In its spatial theorem [the projected Gram argument](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L482-L518) uses the plane spanned by position and velocity, which disappears on a radial path.

At quadratic degree the actual coefficient on the circle is

$$
\frac{w}{2}\left[3(u\cos\theta+v\sin\theta)^2-d\right].
$$

Take its values on two perpendicular unit directions and average them. This gives its frequency zero coefficient $A=w(3|b|^2/4-d/2)$. It belongs to degree two, so removing a constant potential leaves it intact. One scalar now suffices,

$$
d=\tfrac32 |b|^2-2A/w.
$$

For fixed $w,b$, an error $\delta A$ costs exactly $2|\delta A|/w$ in $d$. For the twins with $R=1$ and $1/\sqrt2$ the fastest cosine coefficient is $3/4$ in both, while $A$ is $+1/4$ and $-1/4$. With the high readings alone no decoder works for both. With the mean, the entire family is resolved up to reflection. If the individual mass is already assigned to its node, $R=\beta/w$ works even earlier.

## Any finite number of sites

**Our extension.** Keep one more band of the same static Taylor expansion. For $0\le m<p$ let $B_m$ be the coefficient of $\rho^{m+2}z^m$. There are exactly two choices in the binomial expansion.

* Select $m+2$ linear factors, one rotating backwards. There are $m+2$ possible places for it.
* Select $m$ forward factors and one $-d\rho^2$. There are $m+1$ places for it.

All other choices lose more than two units of frequency. Summing gives

$$
B_m=\sum_i w_i b_i^m
 \left[(m+2)c_{m+2}|b_i|^2-(m+1)c_{m+1}d_i\right].
$$

Subtract $B_m$ from the known first part and divide by $(m+1)c_{m+1}$. This gives the moments of the new weights $w_i d_i$ on the **same nodes**. To eliminate node $a$, take each next moment minus $a$ times the current one. Every remaining weight is multiplied by $b_i-a\ne0$. Repeat, then substitute back. This is the induction in [Nodes.lean](Nodes.lean) and [Nodes.v](Nodes.v). The real system must give $d_i\ge |b_i|^2$. Recover

$$
R_i=1/\sqrt{d_i},\quad \beta_i=w_i R_i,\quad
X_i=(\Re b_i,-\Im b_i,\pm\sqrt{d_i-|b_i|^2})/d_i .
$$

The largest new degree is $p+1$, already within $2p+1$. These are $p$ additional coefficients, possibly complex. This does not give $p$ free measurements in the encounter.

**Why stopping one earlier can fail.** For $p\ge2$ choose real $b_j=j+1$, unit weights and $d_j=b_j^2+2^p$, $0\le j<p$. Add $(-1)^j\binom{p-1}j$ to each $d_j$. Both sets give feasible heights. The changes in moments through $p-2$ vanish by finite differences, while the next one changes by $(-1)^{p-1}(p-1)!$. Thus this prefix length is sharp in the worst case for this sequence of readings. Other sensing designs may use fewer.

**Motion, if requested.** Keep the paper's first and second derivative data. Its [identities before dividing by the transverse speed](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L469-L502) recover $a=X\cdot T/R^2$, $v_T=\Pi T/R^2$ and $d_*=|T|^2/R^2$. With $d$ known, recover the horizontal velocity from $v_T/d$. Then $X_3T_3=a/d-X_{\rm hor}\cdot T_{\rm hor}$ and $T_3^2=d_*/d-|T_{\rm hor}|^2$. When $X_3=0$ the sign of $T_3$ is free under the same reflection. No division by transverse speed is needed. These are algebraic observations about straight-path data. [The encounter](ENCOUNTER.md) supplies a different set of readings.
