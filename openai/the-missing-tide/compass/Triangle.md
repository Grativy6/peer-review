# The triangle that gives the sign away

[Compass audit](../CLOSING.md) · [Verification](README.md)

Place three bodies at the corners of an isosceles triangle. The two equal arms start to grow apart in length. In one sky that difference speeds up. In its rival it slows down. To tell which sky we have, watch those two lengths with a clock. No external north is needed.

## Same initial evidence

Use five unit masses with gravitational constant one, $0<a<L/2$ and $u,v>0$. Positions and velocities are initially expressed relative to the triple's center. The sign $\sigma$ is either $+1$ or $-1$. Only the initial height of one exterior body changes.

| Body | Position | Velocity |
|---|---|---|
| A | $(a,0,a)$ | $(3u,v,u)$ |
| B | $(a,0,-a)$ | $(-3u,v,u)$ |
| C | $(-2a,0,0)$ | $(0,-2v,-2u)$ |
| P | $(L,0,\sigma L)$ | $(1,0,0)$ |
| Q | $(0,L,0)$ | $(4,0,1)$ |

The inner positions and velocities relative to the triple center agree at time zero. Its spin is $(0,0,6av)$, so take the pole to be $+z$. The two exterior positions have rank two and their projected node moduli are $1/(2L)$ and $1/L$. The transverse vertical components are $-\sigma/2$ and $1$. Both signs are well away from zero. The supplied sign for P changes. No ambiguity of site order is involved.

**Straight-path test.** In [III’s measurement](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L380-L420), P's horizontal numerator is $L+t$ and its squared radius is $(L+t)^2+L^2$ for both signs. Q is unchanged. All highest moments and their derivatives agree wherever defined. Yet the two exterior bodies' squared separation in the affine test is

$$
(L-3t)^2 + L^2 + (\sigma L-t)^2 .
$$

Its initial derivative is $-8L$ or $-4L$. This rate uses only initial data, so it is also the exact instantaneous derivative in the Newtonian dynamics. A global change of axes cannot turn one into the other.

**Conserved levels.** For each world subtract the system centroid $(L,L,\sigma L)/5$ and the same bulk velocity $(5,0,1)/5$. Total momentum vanishes. All ten initial pair distances agree as a multiset. Reflection interchanges PA and PB, while PC and PQ keep their lengths. The barycentric kinetic energy and total angular momentum are

$$
K=12u^2+3v^2+32/5,\qquad J=(4L/5,L/5,6av-3L).
$$

In particular, the moving exterior contributes $(L,\sigma L,-4L)$ before the centroid correction. Subtract the centroid crossed with total momentum $(5,0,1)$ to get the first two components and the $-3L$ above. Both the energy and the entire angular momentum vector agree between worlds.

If zero total energy is desired, set $a=1/10$, take any $L\ge1$ and write $W=\sum_{i<j}1/r_{ij}$. The triangle alone gives $(1/2+2/\sqrt{10})/a>32/5$, so $u=v=\sqrt{(W-32/5)/15}$ works in both worlds. The exterior scale can grow arbitrarily. To use total mass one with $G=1$, divide all masses by five and velocities by $\sqrt5$. This common change preserves the comparisons. These initial data do not assert membership in the paper’s complete installation or even the same prescribed sign patch.

## The independent measurement

For actual trajectories define

$$
F(t)=|A(t)-C(t)|^2-|B(t)-C(t)|^2.
$$

The two arms are equal initially and $F'(0)=48au>0$. We can identify the lengthening arm by its initial rate. For any displacement $r$, $(|r|^2)''=2|\dot r|^2+2r\cdot\ddot r$. The relative velocity norms on the two arms agree. The initial forces from the inner triangle and Q respect the reflection exchanging A and B. They cancel in the difference, leaving only P's pull.

Write $d_+=\sqrt2(L-a)$, $d_-=\sqrt{2(L^2+a^2)}$, $d_C=\sqrt{(L+2a)^2+L^2}$. For $\sigma=+1$ these are the PA, PB and PC distances. Substitute the Newton acceleration $(P-X)/|P-X|^3$ on each vertex $X$. Taking the dot products with $(3a,0,\pm a)$ gives

$$
F''(0)=\sigma\,2a\left[
   \frac{4(L-a)}{d_+^3}-\frac{2L-4a}{d_-^3}
      -\frac{2L}{d_C^3}\right].
$$

For the other sign, reflection swaps the two force contributions and reverses the difference. Let $x=a/L$, $p=d_-/(\sqrt2 L)>1$ and $q=d_C/(\sqrt2 L)>1$. Removing the positive factor $L/(\sqrt2 L)^3$ from the bracket leaves

$$
\frac{4}{(1-x)^2}-\frac{2-4x}{p^3}-\frac{2}{q^3}
>4-(2-4x)-2=4x>0.
$$

Thus the sign of $F''(0)$ equals $\sigma$. The prescribed sign for P is its **negative**. This test distinguishes the candidates for the same prepared inner state. Mirroring the whole experiment would also reverse the external sign relative to the axial pole while leaving every distance unchanged. It is a sign test of squared lengths, invariant under rotations, translations, reflections and positive constant changes of length and time units. It still needs comparable time intervals. Arbitrary changing clock rates would invalidate the second-derivative argument.

All bodies start separated, so the local Newtonian flow is smooth. For sufficiently small positive $h$, the sign of $F(2h)-2F(h)+F(0)$ gives the same answer. No fixed noise margin for every scale is asserted. For fixed $a$, the normalized bracket is $18x+O(x^2)$ since $p^2=1+x^2$ and $q^2=1+2x+2x^2$. The curvature magnitude therefore decays as $9\sqrt2\,a^2/L^3$. At $L=1$, $a=1/10$, $u=v=1$ the common slope is $4.8$ and the curvatures are approximately $\pm0.1327792745$.

This is a local physical distinction within Newton’s model. It does not require straight-line dynamics after the initial instant. It also does not establish that [the specified processor gates](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L9562-L9577) can sample these lengths.
