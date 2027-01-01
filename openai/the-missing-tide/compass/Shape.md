# Can the triangle keep its own time?

[Five-body construction](Triangle.md) · [Compass check](../CLOSING.md) · [Replay and scope](README.md)

Chris Pang brought two checks from a discussion with Gemini. Newtonian similarity passes. An ordinary ratio can lose the sign of the curvature. A different comparison works even when timestamps are removed.

## 1. What survives the change of units?

Let $U=|A-C|^2$, $V=|B-C|^2$, $F=U-V$, $S=U+V$ for the [five-body family](Triangle.md). At the initial instant $F=0$, $S=20a^2$, $S'=0$ and $F'=48au>0$. The two hypotheses give opposite nonzero $F''$.

When positions transform as $\widetilde X(t)=4X(t/8)$ with masses fixed, the acceleration is divided by 16, exactly as prescribed by the inverse-square force. The three observables transform as follows.

| Quantity | Value factor at corresponding events | Second derivative factor |
|---|---:|---:|
| Difference of squared lengths $F$ | 16 | $1/4$ |
| Difference of lengths $\sqrt U-\sqrt V$ | 4 | $1/16$ |
| Normalized difference $D=F/S$ | 1 | $1/64$ |

All three preserve the sign. At this cut the two lengths have opposite first derivatives, so the difference of lengths has second derivative $F''/(2\sqrt U)$. Also $D''=F''/S$. This is the exact Newtonian similarity of [Paper III’s scale convention](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L1422-L1428). The downward and upward signs here refer to changing lengths in the selected family.

## 2. A ratio can fool us

For $r=\sqrt{U/V}$ we have $(1-D)r^2=1+D$. At the crossing $r=1,D=0$. Differentiating twice gives

$$
r'=D',\qquad r''=D''+(D')^2.
$$

Thus the ratio has a positive extra term. It transforms correctly under the scale change but its curvature need not have the desired sign. The log ratio works at this crossing, since $(\log r)''=D''$ there.

At $a=1/10$, $L=v=1$, $u=1/4$, $D'=6$ for both skies.

| Sky | $F''$ | $D''$ | Ordinary ratio $r''$ |
|---|---:|---:|---:|
| $\sigma=+1$ | +0.132779 | +0.663896 | +36.663896 |
| $\sigma=-1$ | −0.132779 | −0.663896 | +35.336104 |

The two ratio curvatures are still numerically different. Testing **only their signs** would fail.

## 3. Set the sampling marks by shape instead

At the initial isosceles triangle the short base has squared length $T=|A-B|^2=4a^2$. The equal arms have squared lengths $10a^2$. Near the crossing, mark the arm that becomes longer as A's arm. This fixes the forward branch using observed lengths. Form two numbers from each snapshot,

$$
D=\frac{U-V}{U+V},\qquad Z=\frac{T}{U+V}.
$$

Both are unchanged by rotating, translating, reflecting or rescaling the whole triangle, even if the image scale changes between snapshots. Because $D'(0)=12u/(5a)>0$, the imbalance $D$ is itself a local clock. The short base stays identifiable by continuity. Record $Z$ as a function of $D$ as the triangle changes. This needs ordered observations at the specified shape thresholds and the true side lengths up to a common scale within each observation. Ordinary perspective images alone need not supply these lengths. It does not need a calibrated time lapse between images.

Here $Z(0)=1/5$ and $Z'(0)=0$, since both $T'$ and $S'$ vanish. For derivatives with respect to Newtonian time on the right, the chain rule gives

$$
\left.\frac{d^3 Z}{dD^3}\right|_0
=\frac{D'Z'''-3D''Z''}{(D')^4}.
$$

The left side is a property of the curve in the space of triangle shapes. To sample its sign, record at imbalances $0,h,2h,3h$. For sufficiently small positive $h$, use the sign of

$$
Z(3h)-3Z(2h)+3Z(h)-Z(0).
$$

The quotient by $h^3$ tends to the displayed derivative. This is an existence result for small steps, with no guaranteed hardware tolerance.

## 4. Why opposite signs occur

Here is a hand argument for a whole regime. Fix $a=1/10$, $L\ge1$ and $v>0$, then take sufficiently small positive $u$. For each body let $f$ be its initial Newtonian acceleration. Define $E_z=f_{Az}-f_{Bz}$ and $E_x=f_{Ax}+f_{Bx}-2f_{Cx}$. Expanding the three squared lengths gives

$$
S Z''=T''-S''/5
=\frac{288u^2-36v^2}{5}+\frac{6a}{5}(3E_z-E_x).
$$

The internal forces contribute $(-3/2+12/10^{3/2})/a^2<-1/a^2$ to $3E_z-E_x$. Indeed $E_z$ internally is $(-1/2-2/10^{3/2})/a^2$ and $E_x$ is $-18/(10^{3/2}a^2)$. Each inner body is at least $L-2a\ge0.8$ from each exterior source. Its external acceleration has norm at most $2/0.8^2$. The absolute external contribution to the combination is bounded by $(3\cdot 2+4)2/0.8^2=31.25<100$.

Thus at $u=0$, $Z''<0$ in both skies. The derivative $D''$ is independent of $u$ and has sign $\sigma$. The initial positions are collision-free and $Z'''$ stays bounded as $u\to0$ because each pair force is smooth there and all initial velocities remain bounded. Consequently $D'Z'''-3D''Z''$ tends to a nonzero number of sign $\sigma$. For sufficiently small positive $u$ the same holds by continuity. We only divide by $(D')^4$ **after** taking $u>0$. The argument remains valid if $v$ varies continuously to a finite positive limit, including the zero-energy choice $v^2=(W-32/5-12u^2)/3$ from [the level calculation](Triangle.md).

## 5. A specific check and a control

[shape_check.py](shape_check.py) encloses all ten initial force and force-rate contributions using rational intervals. For pair displacement $r$ and relative velocity $w$ the rate of the inverse-square force is $(w-3r(r\cdot w)/|r|^2)/|r|^3$. For each squared side length its third derivative is $6\,\Delta v\cdot\Delta f+2\,\Delta x\cdot\Delta\dot f$. These give all quantities on the right of the chain rule independently of the small-$u$ argument.

For the same $a,L,v,u$ as the table, the shape derivatives are enclosed respectively in $(0.1330,0.1331)$ and $(-0.1735,-0.1734)$. The [checks](calculations.txt) repeat under fourfold length and eightfold time scaling. At $u=1$ both shape derivatives are negative. The sign test has a real limitation, even though the clocked test still distinguishes the two cases there.

These statements discriminate two specified initial conditions. They do not reconstruct arbitrary skies or establish that [the paper’s processor](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L9562-L9577) can trigger measurements at these shape thresholds. The paired proofs check the algebraic identities after differentiation. The dynamics and the continuity argument are on paper.
