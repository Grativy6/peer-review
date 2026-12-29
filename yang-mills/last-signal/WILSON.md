# One neighboring slice per selected direction

[Overview](README.md) · [Score proof](PROOF.md) · [Lean result](AcrossCutoffs.lean) · [Reproduction](VERIFY.md)

## Which family

Use the stationary SU(2) `LongClock.Family u A` from [WilsonRun](https://github.com/Grativy6/peer-review/blob/f76baf945681d86e7b361f80c0498ae67fd74d3e/yang-mills/the-long-clock/WilsonRun.lean). The earlier `running_family` supplies such a family under the authors' physical running hypothesis and positivity conditions. The new test works for every such family. It never selects a favorable coupling at each size.

At site $i=(d,v)$ use the paper's compatible lattice of side $(v+2)2^d$, mesh $a=A/2^d$, transfer $T_i$ and coupling $\beta=4/u_d^2$. Physical side length is $A(v+2)$. An eventual site statement means all sufficiently large $d$, then all sufficiently large $v$ at that $d$. A frequent statement means arbitrarily large $d$, each with arbitrarily large $v$.

Use a nonnegative self-adjoint generator $D$ on a complex Hilbert space, with a unit vector $\Omega$ in its kernel. Take nonzero $x_j$ whose complex span is dense in $\Omega^\perp$. Drop null generators such as the centered unit. A finite nonempty list may be repeated. The kernel may initially be larger than the vacuum line.

For each label supply lattice vectors $z_{j,i}$ in the corresponding Wilson sector. For each fixed label and each positive even integer $h$, assume

$$
c_{j,i}(\lceil h/a\rceil)\longrightarrow F_j(h),\qquad
c_{j,i}(l)=\operatorname{Re}\langle z_{j,i},T_i^l z_{j,i}\rangle.
$$

At time one only convergence to some finite number is needed. These assumptions describe what the supplied vectors must do. Identifying the fields, providing matched vectors and proving their totality for the intended physical theory remain separate obligations. See [Shabir, Gunara and Faizal, p. 526](https://arxiv.org/pdf/2612.30552v1#page=526).

## Actual readings

Put $k=\lceil 1/a\rceil$, $h_n=2(n+1)k$. Use scores $c_{j,i}(h_n)/(1+c_{j,i}(h_0))$ for the [two-label comparison](PROOF.md). They are log-convex by taking powers of $T_i^k$. At each fixed $j,n$ they converge to the continuum scores by the previous rounding bound. This uses no simultaneous convergence across a growing list, no matching at zero and no time derivative matching. [CutoffContest](CutoffContest.lean)

Call the local winner $w_{i,n}$. Prepare just this one signal,

$$
y=T_i^{(n+2)k}z_{w_{i,n},i}.
$$

Under the actual stationary path law let $J_l$ be insertion at time slice $l$ after the ground-state transformation. A **hit at rate $m$** means

$$
\underbrace{\Vert J_0 y-J_1 y\Vert^2}_{\text{one adjacent pair}}
\ \ge\ 2(1-e^{-ma})\Vert y\Vert^2.
$$

The left-hand side equals $2(\Vert y\Vert^2-\operatorname{Re}\langle y,T_i y\rangle)$. This is a squared mean in the path law. One pair denotes the two slice positions. A single random draw would not determine that mean. There is also a growing preparation time. [Neighbor](Neighbor.lean)

## Why the lattice test works

Write $c$ for the winner's return on this one lattice. A hit says $c(h_{n+1}+1)\le e^{-ma}c(h_{n+1})$. Positive-transfer log-convexity propagates that upper cap backwards. A miss propagates a lower cap forwards. Since $1\le ak<1+a$,

$$
\begin{aligned}
\text{hit}&\ \Longrightarrow\ c(h_{n+1})\le e^{-2m}c(h_n),\\
\text{miss}&\ \Longrightarrow\ c(h_{n+2})\ge e^{-2m(1+a)}c(h_{n+1}).
\end{aligned}
$$

These inequalities use no division by $c$. The first pays for the window just completed. The second uses the next window. [OneStep](OneStep.lean)

Define `Seen(m)` by the quantifiers

$$
\forall N,\ \forall d_0,\ \exists d\ge d_0,\ \forall v_0,\ \exists v\ge v_0,\
\exists n\ge N,\quad \text{hit at }(d,v,n).
$$

In particular $n$ may depend on both lattice indices. For every $m>0$,

1. `Seen(m)` implies the spectral conclusion at $m$. If a common cap failed, the [persistence proof](PROOF.md) would produce a fixed challenger crossing a strict threshold at one fixed age. Only this reading needs transferring to all sufficiently fine, large sites. Once across, the local contest on each site keeps the threshold forever. Thus for some $N$ **every** round $n\ge N$ misses on all those sites. [Uniform failure](MovingTarget.lean)
2. A spectral bound at $m$ implies eventual hits at each fixed round for every $0<t<m$. For a fixed label the strict slack and positive continuum return contradict the forward miss bound in the limit. Only finitely many labels can win a fixed round, so tie choices are harmless.
3. The bound at $m$ is equivalent to `Seen(t)` for all $0<t<m$. Continuity closes the endpoint. In particular existence of *some* positive common bound is equivalent to `Seen(t)` at *one* positive rate. [Exact result](AcrossCutoffs.lean)

Consequently `Seen(m)` gives for **every** $x\perp\Omega$ and every $n\ge0$,

$$
2(F_x(2n+2)-F_x(2n+4))\ge 2(1-e^{-2m})F_x(2n+2).
$$

At $n=0$ this is precisely the original target. No new matching for linear combinations is necessary. [All directions](PriceOfMotion.lean)

## Why the quantifiers matter

A true bound need not make every rapidly growing schedule pass. As a scalar control, take $g_i(n)=(1-2^{-i})(3/4)^n+2^{-i}(99/100)^n$. Every fixed window converges to the fast law. At $n=4i$ the slow component dominates since $(99/75)^4>2$. The ratio tends to $99/100$ despite the limit family's $3/4$. Even a positive, nonstationary contaminant suffices. This is a hand calculation with a [rational check](check.py). Requiring success on one imposed diagonal could discard valid families.

## The cost of a selected update

For a second route to a hit, feed the previous full stationary slab test the input $T_i^{(n+1)k}z_{w_{i,n},i}$. Its built-in heating supplies the remaining $k$ steps. For an admissible slab with squared displacement $H$ and root mean square duration $s$, it suffices that

$$
\boxed{H\ \ge\ m(64a+16a\sqrt\beta\,s)\,\Vert y\Vert^2.}
$$

The [previous speed estimate](https://github.com/Grativy6/peer-review/blob/f76baf945681d86e7b361f80c0498ae67fd74d3e/yang-mills/the-long-clock/LongTest.lean) bounds $H$ above by $(64+16\sqrt\beta\,s)(\Vert y\Vert^2-\operatorname{Re}\langle y,T_i y\rangle)$. Combining the two inequalities and using $1-ma\le e^{-ma}$ gives the hit. The earlier slab hypotheses on the analytic record, common stationary flight and joint displacements are still required. No fixed lower bound for $H/\Vert y\Vert^2$ or fixed ceiling on $s$ is needed separately. [One slab](PriceOfMotion.lean)

## Unresolved

The cost inequality is sufficient. Its necessity has not been established. The adjacent-pair criterion gives both directions with the stated endpoint convention. Proving a cofinal lower estimate under physical running and matching is the outstanding step. Neither the contest nor the existence of individual positive responses proves it.

