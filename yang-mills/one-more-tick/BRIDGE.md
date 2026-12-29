# The retained rate need only be m

[Overview](README.md) · [Probe construction](MEASURE.md) · [Full-time comparison](CLOCK.md)

## The precise change

In the [published Lean development](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0), read WilsonSectorPhysical.lean, WilsonSectorSpectral.lean, WilsonSectorTorus.lean and RetainedWilson.lean together. The source predicate **retainedTest** requires a centered retained transfer-form bound of $2m$ to imply a physical floor $m$ for the indicated tail allowance. This is a sufficient condition. Our argument makes the condition weaker using a property already available in the physical model. It does not disprove the earlier theorem.

Let $S$ be the normalized, self-adjoint, positive semidefinite transfer, $S\omega=\omega$, with unit vacuum $\omega$. Positivity here means nonnegative quadratic form. Positive entries by themselves would be insufficient. Let $P$ be the orthogonal projection onto the retained space $L\ni\omega$, and $Q=I-P$. Write

$$
R(v)=\operatorname{Re}\langle v,Sv\rangle,\qquad
\mathcal E_a(v)=\frac{\|v\|^2-R(v)}a.
$$

Use **the whole discarded column**, $\|Sy\|\le \epsilon\|y\|$ for every $y\perp L$. Merely bounding $\|Q S Q\|$ would omit the part that returns. Assume $R(x)\le\mu\|x\|^2$ on $L\cap\omega^\perp$, with $\mu>0$. For $\tau>0$,

$$
\boxed{\ \epsilon^2\le\tau(\tau-\mu)
\quad\Longrightarrow\quad R(u)\le\tau\|u\|^2
\quad (u\perp\omega).\ }
$$

### Why it works

Take $x=Pu$, $y=Qu$, $s=R(u)$, $h=\operatorname{Re}\langle x,Su\rangle$ and $b=\operatorname{Re}\langle Sy,u\rangle$. Then $s=h+b$. Test positivity on one particular vector,

$$
0\le R(\mu u-\tau x)=\mu^2 s-2\mu\tau h+\tau^2 R(x).
$$

Use the retained inequality and divide by $\mu$. The discarded term is bounded using the *same* $u$,

$$
2\tau h\le\mu s+\tau^2\|x\|^2,\qquad
2\tau b\le 2\tau\epsilon\|y\|\|u\|
\le \tau^2\|y\|^2+\epsilon^2\|u\|^2.
$$

Add and use orthogonality. This gives $(2\tau-\mu)s\le(\tau^2+\epsilon^2)\|u\|^2$. The budget implies $\mu\le\tau$ and the claimed conclusion follows. No eigenvector, spectral simplicity or commuting projection was needed. [PositiveCompression.bound](PositiveCompression.lean) checks this over a complex Hilbert space.

## Put the physical clock back

Set $t=am$, $\tau=e^{-t}$ and $\epsilon=t/2$. For $0<t\le1/2$,

$$
e^{-t}\ge1-t+\tfrac5{12}t^2,\qquad e^{-t}\ge\tfrac35.
$$

Consequently $e^{-t}(e^{-t}-(1-t))\ge t^2/4$. Thus $\mu=1-t$ suffices. That says exactly $\mathcal E_a(x)\ge m\|x\|^2$. The physical transfer is positive because evolution over one step is the square of the self-adjoint half-step. Converting the resulting full transfer cap $e^{-am}$ through the original spectral calculus gives a floor $m$ for the Hamiltonian. [WilsonBridge](WilsonBridge.lean) checks the half-step argument and the exact conversion using the release's **VacuumHamiltonian**.

A full floor $m$ conversely gives the necessary retained transfer-form bound $(1-e^{-am})/a$, which tends to $m$. The sharper sufficient value is $(1-\tau+\epsilon^2/\tau)/a$. For $\epsilon=am/2$ the difference between these sufficient and necessary values is just $a m^2 e^{am}/4$. The endpoints should not be equated at a nonzero step. [BandLimit.recover_rate](BandLimit.lean) formalizes the limiting comparison.

## If the vacuum is unknown

Let $K$ be the unnormalized raw kernel operator. Choose any **unit** trial $p$ in the physical space. Use the projected polynomial rows together with $p$, and test

$$
\operatorname{Re}\langle x,Kx\rangle
  \le (1-am)\operatorname{Re}\langle p,Kp\rangle\,\|x\|^2,
  \quad x\in L,\quad x\perp p.
$$

The reference matrix element is at most the full normalization. This yields the retained estimate off $p$. The same positive-column calculation yields a full estimate off $p$. The authors' **trial_to_center** then supplies nonzero overlap with the true vacuum and the centered conclusion. [TrialProbe.concrete_trial](TrialProbe.lean) checks the raw implication on the actual torus. This test removes the unknown vacuum and normalization from the inequality, while the attribution of a continuum observable is a separate problem. Success is not promised for arbitrary $p$.

## How sharp is the one-reading guarantee?

The cutoff $\mu_*=\tau-\epsilon^2/\tau$ is optimal **given only the abstract positive-column information**, for $0<\epsilon<\tau<1$. Here is a family retaining one centered direction. Use two modes with returns $\lambda,k$, where $0<k<\epsilon<\tau<\lambda<1$. Choose the hidden direction with squared weight

$$
w=\frac{\epsilon^2-k^2}{\lambda^2-k^2}
$$

on the first mode. Its column has norm exactly $\epsilon$. The perpendicular retained direction has return $\lambda-(\epsilon^2-k^2)/(\lambda+k)$. As $\lambda$ approaches $\tau$ from above and $k$ decreases to zero, this approaches $\mu_*$ from above. A slightly larger allowed cap can therefore admit an unsafe model. [Bench.price_family](Bench.lean) checks the finite identities. The limiting argument is by continuity.

This example can have a genuine stationary law. With uniform measure on four sign pairs, give the constant mode eigenvalue 1, the first sign eigenvalue $\lambda$, and both other centered modes eigenvalue $k$. The matrix entries are $k\,\mathbf1_{i=j}+(1-k)/4+(\lambda-k)s_i s_j/4$ with $s_i=\pm1$ balanced. They are strictly positive. Rotate the retained and hidden directions inside the first two centered modes and keep the third hidden. The largest hidden-column norm stays $\epsilon$. This example makes no claim of realization by a Wilson action or the paper's particular rows.

## Unresolved

This sharp abstract comparison does not price a Wilson-specific improvement from locality, further symmetry or the exact row construction. The measured cap must still be established on every required lattice.

