# What does the encounter actually need?

Review 22 · OpenAI family 391 · Papers I and II, 29 December 2026 editions

**Finding.** A spatial tide can hide distance on an exactly radial path. The launch used in Paper I deliberately stays away from that degeneracy. Paper II calibrates a different set of unknowns inside the close triple. These are two distinct places to check before treating a repair of the tidal inverse as a correction to the explosion argument.

## I · How can infinitely many flights fit before a deadline?

[Theorem 1.1](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex#L129-L180) distinguishes finite-time escape on positive phase volume from complete superlinear escape on positive phase volume. The construction must leave enough volume for the later encounters **and** produce the right physical clock. The two requirements can pull in opposite directions.

I checked the exponents in the [proof of Theorem 1.1](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex#L586-L599) against the [units in §6](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex#L2499-L2503), the [strict flux inequality in §10.1](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex#L4003-L4028) and [the clock in §13](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex#L6257-L6333). With $d$ spatial dimensions, $N$ bodies, $q=d(d-1)/2$ angular components and $p=2+\rho$, the flux margin is

$$
\mathcal S=d(N-4)-q+1-\frac{d(N-1)-1-q}{p}.
$$

| Proposed behavior | $N$ | $\rho$ | $p$ | $\mathcal S$ in the plane | $\mathcal S$ in space |
|---|---:|---:|---:|---:|---:|
| Finite-time escape | 6 | $4/5$ | $14/5$ | $8/7$ | $1/14$ |
| Complete superlinear escape | 5 | $9$ | $11$ | $16/11$ | $3/11$ |

The tight entry is $4-11(5/14)=1/14$. Each extra body adds $d(1-1/p)>0$. As a stress test, drop from six to five bodies while still requiring finite time. Then $2<p<3$. The planar margin $2-6/p$ and spatial margin $1-8/p$ are both negative. That closes this construction route. The exclusion of other positive-volume mechanisms below threshold requires the paper's separate argument.

The velocity unit is $V_k=g^k$ with $g>1$. Given the paper's periodic positive duration factors and vanishing relative errors, one flight takes time comparable to $V_k^{\rho-1}$ while its diameter is comparable to $V_k^\rho$. The finite-time choice gives a geometric tail comparable to $V_k^{-1/5}$, so diameter grows like $(T-t)^{-4}$ up to constant factors. The complete choice gives elapsed time comparable to $V_k^8$, hence diameter comparable to $t^{9/8}$. Converting sectional flux into positive volume still needs the [launch and injectivity estimates](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex#L6092-L6174). The accumulated error there is absolute. A rare subclass could fit entirely inside it.

### Which exterior sites qualify?

In [§9.1](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex#L3618-L3637) the exterior positions relative to the triple center must have rank at least $d-1$. Projected node moduli must stay separated, ordered and bounded below. In space set $U_\perp=U-(X\cdot U)X/|X|^2$. Both $|U_\perp|$ and $|\mathbf p\cdot U_\perp|$ must be comparable to a positive scale $h_2$, with the latter component's sign prescribed. Here $\mathbf p$ is the triple's pole.

The [roll argument in §8](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex#L3245-L3278) has a concrete reason to work. With scaled components $(x_1,h_2 x_2)$ and $(v_1,h_2 v_2)$, the second component of $U_\perp/h_2$ tends to $(x_1v_2-v_1x_2)/x_1$. The [layout determinant bound](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex#L2512-L2522) keeps this nonzero. A roll avoids the finitely many forbidden alignments. If $U=aX$, no roll can help. That example tests the scope of the inverse in Paper III §2. It does not violate the launch assumptions.

## II · Can a derivative test become an actual reading?

[Theorem 1.2](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem-December-29-2026/build/main.tex#L436-L507) supplies compact returns sensitive to $z=(j,m_1,m_2)$, with $m_3=1-m_1-m_2$ in triple units. The rank-three test initially uses first jets, meaning values and first derivatives. The observations needed at finite depth must be values at allowed positions.

Here is my check of [Proposition 28.3](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem-December-29-2026/build/main.tex#L19432-L19563). Give each of three parameter-response rows its own wide argument $Y_i$ and take the determinant. Operating on a row by evaluation or one partial derivative at zero acts on that row alone. Multilinearity therefore gives a nonzero Taylor coefficient of total degree at most three. Under $Y_i=\tau^3u_i$ a degree-$k$ term gains $\tau^{3k}$. The smallest guaranteed scale is $\tau^9$. It can occur already for the abstract diagonal matrix with diagonal entries $Y_{1,1},Y_{2,1},Y_{3,1}$. This example checks the scaling alone.

On a parameter patch lower-degree terms may reappear and cancel an individual sample. A fixed invertible polynomial evaluation matrix bounds the largest sample below by a constant times the largest coefficient. The cubic Taylor remainder is $O(\tau^{12})$, while the required column error is $o(\tau^9)$. Both leave room at the worst scale. Four nodes per axis suffice for cubic interpolation, and the square minor uses $\binom{6d+3}{3}$ joint positions, 455 in the plane or 1,330 in space.

[Paper III §4](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L1948-L2024) imports this step. Its [description of the calls](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L1225-L1239) separates the compact parameter tests from the long excursion that amplifies the exterior field. This calculation licenses interpolation of available responses. It supplies no additional tidal harmonic by itself.

## Limits of the review

The checks above are pencil calculations on specified steps. I assumed the underlying layout, flux estimates and rank hypotheses. I did not reproduce [Paper II's four computer checks](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem-December-29-2026/build/main.tex#L608-L637), the global construction or the small-body exclusions. Links point to the paper sources at revision a2bbc6f.
