# What the two energy balances determine

[Review](README.md) · [Experiment](https://grativy6.github.io/peer-review/two-flashes/explore.html) · [Verification](VERIFY.md)

## The 1905 calculation

The first part uses [Einstein’s light-energy transformation](https://upload.wikimedia.org/wikipedia/commons/thumb/d/da/Einstein-Energieinhalt.djvu/page1-960px-Einstein-Energieinhalt.djvu.jpg), energy balance and two explicit calibration conditions. The second part, beginning at [Recoil](#recoil), uses modern four-momentum. The Lean modules keep these premises separate.

Write $b=v/c$, $\gamma=(1-b^2)^{-1/2}$ and $u=\cos\theta$, where $\theta$ is the first ray’s angle to the boost. The two pulse energies are $L/2$ each in the original frame. In the moving frame they are

$$
\frac{\gamma L}{2}(1-bu),\qquad \frac{\gamma L}{2}(1+bu).
$$

The angular terms cancel. Let $E_i,H_i$ be the energy of the body in its rest frame and the moving frame. The subscripts 0 and 1 mean before and after. Einstein stipulates a common rest frame. Energy conservation gives $E_0-E_1=L$ and $H_0-H_1=\gamma L$. Hence

$$
(H_0-E_0)-(H_1-E_1)=L(\gamma-1).
$$

Define the offsets $C_i=H_i-E_i-K_i$, with $K_i$ the translational kinetic energies in the moving frame. The algebra alone gives

$$
K_0-K_1+(C_0-C_1)=L(\gamma-1).
$$

### What the reference must preserve

Einstein uses $C_0=C_1$. The common value can depend on the observer. For the low-speed inference, there is an exact weaker condition.

Suppose on a sequence $0<|b|<1$ tending to zero, each $2K_i/b^2$ has a limit $M_i$. This is a translational kinetic-energy calibration. If $K_i=\frac{1}{2} m_i v^2+o(v^2)$, then $M_i=m_i c^2$. No expression for the kinetic energy at large speeds is needed for the following implication.

Rationalize before taking the limit.

$$
\frac{2(\gamma-1)}{b^2}=
\frac{2}{\sqrt{1-b^2}(1+\sqrt{1-b^2})}\longrightarrow1.
$$

Substitution gives both directions of the following equivalence.

$$
M_0-M_1=L \quad\Longleftrightarrow\quad
\frac{2(C_0-C_1)}{b^2}\longrightarrow0.
$$

Thus equal references at each speed are sufficient. Simply agreeing at speed zero would be insufficient. As an algebraic control, let the offset difference be $d(\gamma-1)$ and the kinetic difference $(L-d)(\gamma-1)$. The balances hold and both differences vanish at zero, yet the inferred kinetic coefficient is $L-d$. This tests the inference after removing a premise. It is not a proposed physical alternative to kinetic energy.

With the common offset, $(m_0-m_1)c^2=L$. The [Lean proof](Ledger.lean) takes the kinetic calibration as an input and proves the limiting implication. Identifying the coefficient with the inertia of a specified extended system remains a physical question.

### A second freedom

The comparison of $E_0,E_1$ constrains differences. Adding a common constant to both rest energies preserves that comparison. If a set of transitions all satisfy $\Delta E=c^2\Delta m$, then $E-c^2m$ is constant along any chain of those transitions. The differences alone cannot set that constant or relate disconnected classes of states. This observation concerns what the premises determine. It does not imply a free additive parameter in the modern four-momentum law.

## Recoil

Set $c=1$ for the rest of the note. Use [Particle Data Group, Kinematics, §49.1](https://pdg.lbl.gov/2021/reviews/rpp2021-rev-kinematics.pdf#page=1). Let the energy of each flash be $e>0$ and the energy left in the body be $E>0$, all measured in the initial rest frame. The original rest energy is $E+2e$. Let the light momenta be $p,q$ with lengths $e$ and put $P=p+q$. Four-momentum conservation fixes the residual momentum at $-P$. We require a positive residual rest mass $m$ satisfying

$$m^2+\lVert P\rVert^2=E^2.$$

Under these modern assumptions, the loss of rest mass is

$$
(E+2e)-m=2e+\frac{\lVert P\rVert^2}{E+m}.
$$

The correction equals the recoil kinetic energy. Its sign is fixed and it vanishes exactly when the light carries no net momentum. The result applies to an isolated initial body, two flashes and one residual body, with no other momentum carrier. With ordinary units the energy equation is $(m_0-m_1)c^2=L+K_{\rm recoil}$.

For equal flash energies, $\lVert P\rVert^2=2e^2+2p\cdot q$. A single retained scalar, the dot product or equivalently the opening angle, therefore determines the final mass. [Motion.lean](Motion.lean)

## Which observers suffice?

**Theorem.** In a finite-dimensional real inner product space of dimension at least two, fix $e,E>0$. Admit every pair of light momenta with those energies and positive residual mass under the preceding constraints. Let $U$ be any set of known subluminal observer velocities in units of $c$. Then these statements are equivalent.

1. The vectors in $U$ span the space.
2. The total light energies in those frames determine $m$ for every allowed event.
3. The two labeled light energies in those frames determine $m$ for every allowed event.

A reader also given the initial and final body energies gains no new distinction. The initial boosted energy is fixed and subtracting the flashes supplies the final energy. The observation excludes arrival directions, the emitter’s velocity and any prior guarantee that the rays are opposite.

**Sufficiency.** Total light energy for observer $b$ is $\gamma_b(2e-b\cdot P)$. Dividing by the known nonzero $\gamma_b$ recovers $b\cdot P$. Equal totals make the difference of the two candidate momenta perpendicular to the span of $U$. At full span that difference is zero. The positive mass is then unique. Labeled energies also supply the totals.

**Necessity.** Suppose the span is proper. Choose a unit vector $w$ perpendicular to it and a unit $u$ perpendicular to $w$. For any $0<m\le E$ with $E^2-m^2\le4e^2$, put

$$t=\frac{1}{2}\sqrt{E^2-m^2},\qquad s=\sqrt{e^2-t^2}.$$

Consider two emissions.

| | First pulse | Second pulse | Net momentum | Final rest mass |
| --- | --- | --- | --- | ---: |
| A | $su+tw$ | $-su-tw$ | $0$ | $E$ |
| B | $su+tw$ | $-su+tw$ | $2tw$ | $m$ |

All four momenta have length $e$. The only change is perpendicular to every observer velocity, so each individual reported energy stays fixed. A strict choice $m<E$ always exists. For example take $m=E-\min(E/2,e^2/E)$.

**Stronger statement for totals only.** At $e=5,E=10$ the very same totals $10\gamma_b$ are compatible with every positive final mass up to 10. The labeled readings can vary across this continuum. The construction guarantees equality of the labeled readings within each paired comparison. [Directions.lean](Directions.lean)

### A concrete separation

Take $w$ along $y$, $u$ along $x$, $s=4$ and $t=3$. Then $m=8$. Changing the second flash from $(-4,-3,0)$ to $(-4,3,0)$ leaves every energy reading unchanged for $b_y=0$. The pair with recoil is invisible even to an observer with access to the entire function of those velocities. At $b=(0,3/5,0)$, the second flash changes from $17/2$ to 4. Three boosts along the coordinate axes at speed $3/5$ suffice universally. No two velocities suffice universally. [Example.lean](Example.lean)

The theorem assumes exact numbers. It makes no stability claim for noisy data or nearly coplanar velocity sets.
