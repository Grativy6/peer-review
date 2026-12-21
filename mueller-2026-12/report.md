# Review of Andrew Mueller’s two relativity preprints

**20 December 2026** · [Exact derivation](annulus.md) · [Versions and reproducibility](README.md#versions-and-reproduction) · [Review index](../README.md)

## Summary

Andrew Mueller's two papers contain a valid pointwise curvature test, an incorrect extension of that test to every observer across a whole annulus, and a separate problem with the accuracy assigned to a reconstructed clock. The claim to have derived a universal simultaneity relation also remains open. The static exterior calculations have value on their stated domain.

| Reference | Version reviewed | Identification |
| --- | --- | --- |
| [I. Relativity without a Time Dimension](https://zenodo.org/records/24798002) | v13, 3 December 2026 | Zenodo 24798002. Printed page 1 starts on PDF page 2. The PDF uses the subtitle “Absolute Simultaneity, Co-expansion along the Flow of Space, and the Equivalence Principle.” |
| [II. Time as a Measure of Motion](https://zenodo.org/records/24804406) | v1, 4 December 2026 | Zenodo 24804406. Printed and PDF page numbers agree. |

Both files are named **main.pdf** on Zenodo. Both local copies matched the published byte counts and MD5 values. [Identification and reproduction](README.md#versions-and-reproduction) gives the hashes.

**Coverage.** This AI-assisted review covers both PDFs, including the appendix to I. The technical checks concentrate on the statements below. Page text was extracted and the central displays checked against rendered pages. Some PDF ligatures and equation layouts extract poorly. The review includes exact calculations, with separate hand, Python and Lean checks where stated. The original numerical pipelines, empirical tables, full bibliography, exact Bach–Weyl geometry and claims of priority have not been independently verified. No venue recommendation is implied.

## Main mathematical concerns

### 1. Both papers make a false all-observer statement

**I §3.6, printed pp. 10–11, after (31). II §IV(c), p. 4, after (8).** I says “det E stays positive under every boost”. II extends positivity to the quoted annulus under “every such boost”. The proposed test is necessary for a flat vacuum slice with a specified normal. The issue arises when that normal varies.

In the authors' static weak-field calculation, take $\rho^2/d^2=5/4$. In radial, axial and azimuthal order, with one common positive normalization, the electric spectrum is $(-2,-1,3)$. A boost along the azimuth with $v^2/c^2=2/3$ gives $(-4,1,3)$. Thus

$$
\det E=6,\qquad \det E'=-12,\qquad \det Q'=\det Q=6,\qquad Q=E+iB.
$$

The rapidity is about 1.146, well inside the stated sampling range. The calculation concerns the real electric field of the new observer. The determinant of the complex Weyl matrix is invariant. The sign of the determinant of its real part can change. No claim about the cause of the published numerical result follows from this example.

[The detailed calculation](annulus.md) checks both routes and gives an exact replacement statement. In that leading field, all observers see positive determinant **precisely on the circle** $\rho=d$ within the open annulus. This preserves an obstruction for slices that must cover the circle. Passing the algebraic test elsewhere only removes that particular obstruction. It does not construct a flat slice.

The same note proves the pointwise converse left open in II §IV(b). For real symmetric trace-free $E$ with negative determinant, $K=-\sqrt{-\det E}\,E^{-1}$ solves the algebraic equations. At zero determinant only $E=0$ works. A proof of the distinct exact two-body claim would require separate evidence.

### 2. Paper II's clock loses a term at the order under discussion

**II §VII, p. 6, between (16) and (17).** The text specifies a fixed total energy $E$ in a first post-Newtonian (1PN) calculation. It then uses $dt_J=\lVert dq\rVert_T/\sqrt{2(E-V)}$ to recover time. Here $dt_J$ labels the proposed expression so that it can be compared to inertial coordinate time $dt$.

Take the zero-interaction limit with two equal masses $m$ moving at opposite speeds $v$ and a third test clock at rest. The total momentum is zero. Subtract rest energies, as required by the Newtonian limit of (16). Ordinary free-particle kinematics gives

$$
E=2mc^2(\gamma_v-1)=mv^2+\frac{3mv^4}{4c^2}+O(c^{-4}),\qquad
\lVert dq\rVert_T=\sqrt{2m}\,v\,dt .
$$

Substitution gives

$$
\frac{dt_J}{dt}=1-\frac{3v^2}{8c^2}+O(c^{-4}).
$$

For the stationary clock, both corrections in (17) vanish. In fact, with $x=v^2/c^2$ and $u=\sqrt{1-x}$, the exact ratio from the proposed expression is $\sqrt{u(1+u)/2}$. Its derivative at $x=0$ is $-3/8$. The discrepancy survives in the very clock §VII aims to reconstruct. It is first order in $1/c^2$. The check relies only on the expansion of the free relativistic energy. The same kinetic term follows from the [1PN Lagrangian in Imai, Chiba and Asada, Eq. (1)](https://arxiv.org/pdf/gr-qc/0702076v2#page=5).

**Repair.** For a time-independent regular reduced action, use the energy derivative of the full abbreviated action along the fixed-energy extremal, holding the endpoints fixed. Already for a free particle $d(p\,dx)/dE=dx/v$ at fixed $dx$. Alternatively label the displayed reconstruction Newtonian and restrict the precision claimed for the clock. If $E$ is redefined using only Newtonian kinetic energy, explain how that change is reconciled with fixed total energy in (16). The counterexample concerns time reconstruction. It does not invalidate the spatial variational principle.

### 3. Selecting a rest frame does not finish the construction of a shared now

**I §2.3, (10)–(14), Table 3 and §7.3. II §§II.A–C, pp. 2–3, and §X.** I explicitly lists “that S is physically distinguished” among its postulates. Eq. (12) inverts a Lorentz transformation once the velocity relative to $S$ is supplied. In II the conclusion is stronger, “the absolute frame of Paper I is derived rather than assumed.”

For an isolated special-relativistic system with a specified timelike total four-momentum, the rest four-velocity is unique. The mass-weighted inclination sum is a repackaging of that momentum. In Minkowski space this does select parallel simultaneity planes for that system. The missing argument is how to define a unique total momentum for the cosmological system, compare momenta at different points in curved spacetime, and obtain the proposed slices. Changing which bodies are included can change the rest frame.

A local interpretation would need its own integrability test. For example, in flat spacetime take the rotating rest field inside the light cylinder, with dual one-form proportional to $\alpha=-dt+\Omega r^2d\phi$ in units $c=1$. Then

$$
\alpha\wedge d\alpha=-2\Omega r\,dt\wedge dr\wedge d\phi\ne0
$$

away from the axis for $\Omega\ne0$. A local rest velocity exists everywhere there, yet no family of hypersurfaces has it as normal. This illustrates the missing hypothesis under a *local* reading. It does not refute the global inertial center-of-momentum construction. See [Tsagas, Challinor and Maartens, §1.3.5](https://arxiv.org/pdf/0705.4397v3#page=19).

A closed sequence of boosts that returns the original four-velocity fixes its time direction by construction. The Wigner rotation test concerns Lorentz transformations in a tangent space. It supplies neither the missing cosmological momentum nor a synchronization rule between separated events. II also moves the shared levels from flow time $T$ to static time $t$. By I (27), $c(dT-dt)=-\gamma\,dy$ in the exterior, so constant-$t$ and constant-$T$ slices differ. Present this change as a revised definition and state where it applies.

## Other mathematical concerns

**A scalar equation leaves the lapse undetermined.** I §3.3, “Status”, and §3.4 (25), printed pp. 8–9. The Hamiltonian constraint specifies scalar curvature. Fix the exterior spatial metric $h=(1-2M/R)^{-1}dR^2+R^2d\Omega^2$ in geometric units. It is scalar-flat. Both the Schwarzschild spacetime and the product metric $-dt^2+h$ have this same static slice and satisfy (25) with zero density. For the product metric, the spatial Ricci components in an orthonormal basis are $(-2,1,1)M/R^3$, also components of its four-dimensional Ricci tensor. Thus the product fails the vacuum equations. To check the Ricci values, use proper distance $l$ so that $(dR/dl)^2=1-2M/R$ and $d^2R/dl^2=M/R^2$. The radial sectional curvatures are $-M/R^3$ and the tangential one is $2M/R^3$. The spatial equation needs a lapse equation or equivalent additional input to give the full static geometry. I (22) uses further Einstein equations, which should be credited wherever needed.

**Units and sign.** In I §3.3 immediately before (19), the printed $K^R{}_R=c\,d\beta/dR$ has inverse-time units. In that convention the flat constraint should have right side $16\pi G\rho$ for mass density $\rho$, or one should divide each $K$ by $c$ for inverse-length units. The stated (19) follows with consistent units. In I §4 after (33), a signed inward radial derivative needs $-c(1-\beta)$, as I §3.5 and II (11) already give.

**Radiation.** I §7.4 says the nonzero pure-wave spectrum violates (30). With eigenvalues $(A,-A,0)$ the determinant is zero and satisfies the sign inequality. The stronger algebra rules it out, as II §IV(d) correctly observes. For a *mixed* Coulomb and wave field, relative amplitudes depend on the observer. [The longitudinal boost example](annulus.md#6-two-more-applications-of-the-distinction) shows why the quoted threshold needs a specified observer. A local determinant test alone never establishes flatness throughout a region.

**Charge.** II §IX(b), (20)–(22), specifies $\beta_y=\widetilde Q/R$ and the total squared speed. Completing the square then correctly recovers the Reissner–Nordström metric and Coulomb potential where the stated flow is real. The claim about conserved flux needs the distinction between the potential and its derivative. The area-weighted scalar $\beta_y$ scales as $R$, whereas $R^2\partial_R(-\widetilde Q/R)=\widetilde Q$ is constant. The component along the extra axis is also distinct from the outward spatial normal of the two-sphere. Show which two-form is integrated. Section IX(e) already acknowledges the nonzero five-dimensional $R_{yy}$, so it would be unfair to accuse the paper of hiding that limitation.

## Exposition and organization

Place a short crosswalk at the beginning of II. I (2)–(8) describes advance along a path. II (2) subtracts the observer's own displacement, introduces a shared level $Y=c\tau_s$ and assigns the fourth coordinate of (14) to proper time. II §VI(d) explicitly leaves a formulation in the density axis open. The twins' different clock readings are consistent with this separation. Tell the reader which claims still use the original path and which use the revised level before appealing to either one.

## Claim and scope assessment

The spherical constraint under the stated ansatz, the Schwarzschild exterior, the sign identity and the positive-definite static geodesic construction deserve to be retained. Substituting $E=1/p_\tau$ and $L=p_\phi/p_\tau$ into I (37) gives II (15) for the massive nonradial case. The null case follows separately at $p_\tau=0$. This is a useful common description of paths in the static region. It does not identify the arbitrary shared level with a clock.

Universal rod and clock scaling is a postulate in I §3.1. Deriving composition-independent trajectories additionally needs common dynamics, such as all freely falling test bodies following the same metric geodesics. The strong equivalence principle and general field equations are explicitly imported in I Table 3. Agreement on predictions common to both formulations gives no experimental preference between them.

## Questions for the author

1. What exact radius, boost directions and complex-to-real calculation did the rapidity sweep use? Can its versioned source and command reproduce the witness above?
2. Which energy enters the clock after (16)? Can the three-body free limit reproduce the stationary clock through 1PN?
3. Which global construction supplies the common levels for a rotating or evolving source without a static slicing?

## Suggested revisions

Narrow the all-boost statement, give the exceptional circle and distinguish pointwise algebra from a slicing theorem. Correct the order of time recovery in §VII. State what selects the cosmological frame and which further assumptions yield level sets. Carry the distinctions in I Table 3 through both abstracts and conclusions.

## Overall assessment

The geometric rewritings are worth separating from the stronger physical claims. The two most directly testable corrections concern the boosted tidal tensor and the clock of a body at rest. Both admit short, reproducible checks. The existence of a general physically privileged simultaneity rule remains an additional research question.

