# Why the two turns help

[Start](README.md) · [Experiment](https://grativy6.github.io/peer-review/yang-mills/both-turns/explore.html) · [Whole-family question](WINDOW.md)

## The object of the estimate

On a periodic three-dimensional spatial lattice of side at least two take the unreduced Wilson slab kernel $K$, its positive unit vacuum $\Omega$, top eigenvalue $\lambda$ and product Haar probability $\nu$. Write $w=\Omega^2$, $\rho=w\nu$, $Q(x,y)=\Omega(x)K(x,y)\Omega(y)/\lambda$. Here $Q$ is a density with respect to $\nu\otimes\nu$. It is symmetric and has marginal density $w$.

At site $i$ and round $n$ take the winning input $z$ selected by [the cutoff contest](https://github.com/Grativy6/peer-review/tree/e317ea4b8161c55aea8c15a4d8cf4e90bf568e3a/yang-mills/last-signal/CutoffContest.lean). The physical transfer $T$ is the restriction of the normalized kernel. With $k=\lceil1/a\rceil$ prepare $Y=T^{(n+2)k}z$. The exponent is positive. The last application of the kernel provides a continuous representative of $Y$. Divide by $\Omega$ to obtain $F$ with $Y=\Omega F$ in the unweighted space. [Realization](WilsonReply.lean) · [Prepared winner](ChosenTurn.lean)

By the vacuum equation and the two marginals,

$$
J=\iint Q(x,y)|F(x)-F(y)|^2\,d\nu(x)d\nu(y)
=2(\|Y\|^2-\operatorname{Re}\langle Y,TY\rangle).
$$

The right side also equals the mean squared difference of insertions at times zero and one in the stationary Wilson path law. [Cross term](CrossReading.lean) · [Identity](JointMotion.lean) · [Path-law reading](https://github.com/Grativy6/peer-review/tree/e317ea4b8161c55aea8c15a4d8cf4e90bf568e3a/yang-mills/last-signal/Neighbor.lean#L33)

## 1. Opposite turns in a product

Let $h$ be a fixed left translation of the configuration. On link $e$ choose $b_e\ge 0$ with $\|(\pi(h_e)-I)v\|\le b_e\|v\|$. The same estimate holds for the inverse. The second difference $\pi(h_e)+\pi(h_e)^{-1}-2I$ has norm at most $b_e^2$ by factoring it into two first differences.

For a word with individual displacements bounded by $b_1,\ldots,b_l$, each first difference has norm at most $\sum b_i$. Its second difference has norm at most $(\sum b_i)^2$. On joining two words with respective bounds $b,c$, the two mixed products cost $bc$ each, giving $b^2+2bc+c^2$. The inverses on the backward links retain their order. Taking the normalized real trace preserves the bound. [Opposite](Opposite.lean) · [Four corners](FourCorners.lean)

Write $E=\sum_e b_e^2$ and $P=\sum_\square(\sum_{e\in\square} b_e)^2$. The exponent of $K$ contains one temporal comparison per link and half of the spatial action on each slice. Hold the second slice fixed. Therefore

$$
K(x,y)^2\le A\,K(hx,y)K(h^{-1}x,y),
\qquad A=\exp\{\beta(E+P/2)\}.
$$

Each edge occurs on four spatial squares, so $P\le16E$ by Cauchy–Schwarz. For one changed edge $P=4E$ exactly. Thus $A$ can be taken as $e^{9\beta E}$ for any number of changed links, or $e^{3\beta b^2}$ for one link. [Count](TurningCost.lean) · [Single-edge count](OneEdge.lean)

## 2. The vacuum is part of the calculation

Multiply the square-root kernel inequality by $\Omega(y)$, integrate in $y$, then use Cauchy–Schwarz and $\int K(x,y)\Omega(y)\,d\nu(y)=\lambda\Omega(x)$. This gives $\Omega(x)^2\le A\Omega(hx)\Omega(h^{-1}x)$. Consequently

$$
Q(x,y)^2\le A^2 Q(hx,y) Q(h^{-1}x,y).
$$

The actual ground density changes under the turn. This step pays for it. [VacuumBend](VacuumBend.lean)

## 3. A spatial reading forces a temporal change

Abbreviate $D_h(x)=|F(hx)-F(x)|$, $L(x)=\int Q(x,y)|F(x)-F(y)|^2\,d\nu(y)$. Insert $F(y)$ between the two spatial readings. Twice applying the scalar inequality $2uv\le u^2+v^2$ with the density bound above gives, for $s\ge0$,

$$
2sD_h(x)w(x)\le s^2\big(w(x)+A w(h^{-1}x)\big)+L(x)+A L(hx).
$$

For example the term $2sQ(x,y)|F(hx)-F(y)|$ is bounded by $A s^2 Q(h^{-1}x,y)+A Q(hx,y)|F(hx)-F(y)|^2$. Choose $s=D_h w/(w+A w_-)$ with $w_-(x)=w(h^{-1}x)$, then integrate in $x$. Haar invariance gives

$$
V_h=\int\frac{D_h(x)^2w(x)^2}{w(x)+A w_-(x)}\,d\nu(x)\le(1+A)J.
$$

Since $\int(w+A w_-)\,d\nu=1+A$, another Cauchy–Schwarz gives $R_h^2\le(1+A)V_h$. For one link and $b\le1/\sqrt{3\beta}$, $A\le\mathrm e$. This proves the displayed lower bound in the overview. The intermediate weighted statistic is also usable directly. [Pointwise proof](RowPrice.lean) · [Integration](SpatialReply.lean) · [Winner](NaturalRadius.lean)

## 4. When is it strictly positive?

Starting with a nonzero vacuum-orthogonal input, heat evolution preserves orthogonality and is injective. The resulting $F$ cannot be constant. Some coordinate slice must therefore vary. Connectedness of SU(2) yields a translating element arbitrarily near the identity on that coordinate which changes $F$ somewhere. Continuity, strict positivity of the vacuum and full Haar support give $R_h>0$. We use the authors' coordinate and connectedness lemmas. [SmallLink](SmallLink.lean) · [LiveWinner](LiveWinner.lean)

A zero input gives zero movement. A pure vacuum also gives zero movement. The strict one-site statement explicitly excludes both. A physical family with matched continuum vectors is treated separately in [the finite-window argument](WINDOW.md).

## Relation to the paper

[Shabir, Gunara and Faizal, equation U.164 and following discussion](https://arxiv.org/pdf/2612.30552v1#page=499) control shifts by a worst-case temporal score change. Their sufficient one-link test uses $\beta\sqrt{2w_\pi(g)}\le c$. For the diagonal SU(2) turn in the dial this is $\beta b\le c$. Their statistic uses the smaller of two vacuum densities and an extremal mode. Here the opposite turn controls a product of three densities, giving a quadratic exponent and a different statistic for the selected heated signal. This comparison does not order the two statistics or assert priority.

## What the dial checks

Start with all links equal to the identity. On the second slice take a phase $\phi$ on one link. Change that link on the first slice by $\operatorname{diag}(e^{\pm i\theta},e^{\mp i\theta})$ and let $b=2\sin(\theta/2)$ for $0\le\theta\le\pi$. The separate log ratios are

$$
-\beta(2+\cos\phi)b^2/2\ \pm\ \beta\sin\phi\sin\theta.
$$

Their negative sum equals $\beta(2+\cos\phi)b^2$. At $\phi=0$ the kernel exponent $3\beta b^2$ is attained. This is a hand calculation with [exact arithmetic controls](check.py). Sharpness of the integrated movement bound remains open.

## Unresolved

Small deterministic turns could have very small response on a spatially distributed signal. The comparison permits collective translations at a square-sum cost. It cannot choose a different maximizing turn after seeing each random configuration.
