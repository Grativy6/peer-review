# The compass itself as an extra detector

[Compass audit](../CLOSING.md) · [Length-only alternative](Triangle.md)

**Separate test geometry.** Let the inner positions $q_a$ and velocities relative to their center of mass all be in the horizontal plane at the instant of comparison. The inner angular momentum has positive magnitude $j$ and pole $n$. Use axes with $n=e_z$ at that instant. Keep those axes fixed when differentiating. The previous triangle example used a different inner configuration.

## Torque

With $G=1$, let exterior mass $m_i$ have relative position $X_i=(X_{ih},Z_i)$. Define the two-component vector

$$
W_i=\sum_a \mu_a q_{a,h}|X_i-q_a|^{-3}
$$

from the inner masses $\mu_a$. This vector is unchanged if $Z_i$ reverses sign. For the inner angular momentum $J=jn$, internal force pairs have zero net torque. The acceleration of the center contributes nothing because $\sum\mu_a q_a=0$. The horizontal components of the exterior torque are therefore

$$
\dot J_h=\sum_i m_i Z_i(W_{iy},-W_{ix})=j\dot n_h .
$$

The ideal projected inverse already supplies the masses, horizontal coordinates and absolute heights in calibrated units. In a two-site system, if the two columns $m_i(W_{iy},-W_{ix})$ are linearly independent, observing the pole drift determines the signed heights. This is a test with an **additional** input, the motion of the compass.

The independence condition is attainable. For $X_i=L\xi_i$ with fixed $\xi_i\ne0$ and fixed inner triangle, Taylor expansion gives

$$
W_i=3 L^{-4}\left(\sum_a\mu_a q_{a,h}q_{a,h}^{\mathsf T}\right)
       \xi_{i,h}/|\xi_i|^5+O(L^{-5}).
$$

The constant term cancels by centering. The matrix is positive definite for a noncollinear triangle. Independent horizontal directions give independent columns for sufficiently large $L$. The paper’s general spatial rank hypothesis alone need not imply that horizontal independence.

## At zero height

If $Z_i\ne0$, its radial rate and horizontal position and velocity from the projected inverse determine the signed vertical velocity using $X_i\cdot T_i$. For a source exactly at $Z_i=0$, we can take one more derivative. Inner vertical positions and velocities vanish at the cut, so through first order in time the displayed torque formula holds with the same fixed axes. The terms for a zero-height site in $\ddot J_h$ are exactly $m_i T_{iz}(W_{iy},-W_{ix})$. The derivatives of contributions for already resolved sites can be subtracted using their known states. With the same independent columns we recover the remaining signed velocities. For pole readings use $\ddot J_h=j\ddot n_h+2\dot j\dot n_h$ at the cut. The vertical torque gives $\dot j$ and does not depend on the reflection choices.

**A concrete check.** Keep the two exteriors of [the five-body control](Triangle.md), but place the unit inner masses in an equilateral triangle of radius $r$ in the horizontal plane, one vertex at $(r,0,0)$ and the others at $(-r/2,\pm\sqrt3r/2,0)$. Give the inner triangle a positive tangential spin. Only P contributes to $\dot J_h$ initially. Directly,

$$
\dot J_y=-\sigma Lr
\left[(2L^2-2Lr+r^2)^{-3/2}-(2L^2+Lr+r^2)^{-3/2}\right].
$$

The bracket is positive. The two candidates therefore turn the compass in opposite directions. This is a comparison with the **initial** axes. A chart that resets the pole to north at every sample and discards the chart transformation would lose the effect. One way to compare at this planar cut uses the oriented normal of the triangle itself. Its first derivative vanishes because the relative velocities are planar. For a second derivative the frame acceleration would have to be accounted for.

## Limits

The computation uses local force and torque in Newtonian mechanics. It presumes a calibrated inner state and suitable observations of pole motion. [III’s actual measurements](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L10166-L10185) are different. No direct access to angular acceleration is inferred for that device. The statement about independent columns concerns two exterior sources. More sources require an independent argument.
