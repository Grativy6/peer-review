# Can the three bodies tell?

[Review 22](README.md) · [Static inverse](REPAIR.md) · [Proof boundary](CHECKS.md)

A photograph of a tide, its influence on a passage and the numbers a machine can read after the passage are three different kinds of evidence. Here is how far the extra observation travels.

| Access | Result |
|---|---|
| The paper’s final admissible spatial patch | Yes, indirectly. Its [observation proposition](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L10209-L10228) reconstructs the data for computing the mean. Its [transverse-speed condition](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L10534-L10552) excludes the twins. |
| The leading interaction along the long excursion | Yes, with a calibrated nonzero shape factor. This is a pencil consequence of the paper’s slot and turnaround formulas. |
| The published highest-frequency reduction on radial inputs | Insufficient even with every straight-path derivative. The zero-frequency part drops out under yaw differentiation. |
| The available drift readings on a particular two-site family | A different channel carries the answer. We give a restricted analytic extension below, including the estimate it relies on. The algebra has paired machine proofs. The transfer of the paper’s asymptotic estimates is a hand argument. |
| Arbitrary radial skies and the complete physical steering program | Open here. We have no general extraction of the second band through the gates. |

## 1. The raw tide

Write $Q=(x,y,z)$ in the initial triple axes, $l=ux+vy+hz$ and $N=|Q|^2$, with the [inverted coordinates](REPAIR.md). For the positive single-source kernel, the first interaction after centering is

$$
q_2(Q)=w(3l^2-dN)/2 .
$$

This is the coefficient of $\lambda^3$ in the [encounter expansion](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L7140-L7189). Its four quarter-turn values average to $A(x^2+y^2-2z^2)$. A half-turn alone leaves the second frequency. A single right-angle pair can leave mixed vertical terms.

For the pulled slot generator divided by the action unit, use the negative sign of the Hamiltonian. Averaging the **coefficient** over the four yaws gives

$$
-\Big(\sum_i A_i\Big) S,\qquad S=\int_{\rm slot}\sum_{a=1}^3
\mu_a\big(|Q_{a,\rm hor}|^2-2Q_{a,3}^2\big)\,dt'.
$$

Why can we use the unperturbed slot? At order three there is exactly one interaction. Any transport correction costs another power. The same [variation argument](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L7186-L7205) that the paper uses for the highest harmonic therefore works for this coefficient. The yaw rotation must rotate all comparison positions and momenta together.

Use $R_{\rm turn}$ for the excursion scale, distinct from a source distance. By the [second tensor moment](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L2710-L2727),

$$
S/R_{\rm turn}^{7/2}=C_2(1-3r_3^2)+o(1)
$$

between the two remote cuts, for turnaround ray $r$. The [near-equator choice](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L2646-L2655) gives a margin from the blind cone $3r_3^2=1$. The [compact parts are lower order](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L7290-L7311) with the paper’s choice of scales. Hence the raw signed coefficient separates the two single-site skies. At the blind cone the **leading term** vanishes. A finite slot may retain a smaller signal.

**The obstacle.** The paper [supplies](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L9560-L9577) $f$, translated blanks and $f+\mathcal D^j f$, where $\mathcal D=X_D$. It does not give the value of the slot generator. Also, pure yaw differentiation multiplies a charge-$m$ coefficient by $im\Delta$. At $m=0$ this is zero. The [published filters](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L10317-L10336) deliberately suppress that channel. One cannot divide by its gain.

## 2. Make the missing answer rotate

Use two sites with real nodes $b_1=1,b_2=2$, weights $w_1=w_2=1$ and inverted heights $(h_1,h_2)=(2t,-t)$, $0\le t\le1$. Here $t$ labels skies. Both initial exterior velocities are zero. The sites have

$$
X_i=(b_i,0,h_i)/(b_i^2+h_i^2),\qquad \beta_i=1/\sqrt{b_i^2+h_i^2}.
$$

They are distinct and clear on this compact interval. Work in [III’s normalized coordinates](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L6416-L6437) with fixed discrete settings and internal parameters. Changing $\beta$ can change $M_T$. The parameters $c,j$ are held in their specified units. These are permitted calibration tests. No claim is made that they are launch states of Paper I. Initial zero velocities do not freeze the actual exterior motion forever.

Every stripped high moment is $1+2^m$. Yet the mean we want is

$$
A_{\rm sum}=5/4-(5/2)t^2.
$$

Subtract the baseline $t=0$. The quadrupole difference is $(5/2)t^2(2z^2-x^2-y^2)$, entirely charge zero. The next coefficient of the positive kernel, at order $\lambda^4$, is the cubic $w(5l^3-3ldN)/2$. Its exact difference, with $H=x^2+y^2$, is

$$
\underbrace{-9t^2x(H-4z^2)}_{\text{one cycle}}
-\underbrace{\tfrac{15}2tz(x^2-y^2)}_{\text{two cycles}}
+\underbrace{\tfrac{3t+7t^3}2 z(2z^2-3H)}_{\text{constant in yaw}}.
$$

The once-per-turn part is the desired $t^2$. The twice-per-turn part varies as $t$. Ignoring it would corrupt the estimate even with exact arithmetic. Equivalently the positive first harmonic for a general site is $(3/16)wb(|b|^2-4h^2)Q_+(H-4z^2)$, with $Q_+=x+iy$. The sum of those exterior weights is $U=9-24t^2$, so $A_{\rm sum}=(15+5U)/48$.

## 3. Transfer to the paper’s drift readings

**Restricted claim.** In the analytic gate model, take the paper’s buffered calibration and scale hierarchy, with a near-equatorial ray bounded away from $5r_3^2=1$. For this family, the four derivatives of $f$ available from the gates, with the internal calibration and predicted baselines, yield $t^2+O_A(\lambda)$ at $\lambda=L^{-1}$. On $1/4\le t\le1$ the exact readings separate the parameter on a sufficiently small convex calibration patch for all sufficiently large $L$. Here $O_A(\lambda^k)$ has the paper’s meaning $\lambda^k L^{O(A)}$ with the hierarchy exponent $A$ chosen sufficiently small. The symbol $A_{\rm sum}$ denotes a different quantity.

This is our pencil extension. In particular [CH3](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L9431-L9444) states the multiplier bound only at the fastest harmonics. The following is the additional reasoning needed for order four, frequency one.

1. **One insertion.** Interactions start at order three, so products start at six. A fourth-order term is a cubic insertion or a quadrupole with one extra order of exterior propagation. The [comparison propagation](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L10368-L10381) at the extra order is $\sum T_i\cdot\partial_{X_i}$, zero on this entire test family. The bracket with any comparison base coefficient uses only $B,I$ and standard offset pairs. At order zero these cause yaw or internal operations. At order one the only extra exterior action on a position-dependent insertion is again this translation. Acceleration costs two orders. To check repeated brackets, first retain the full velocity dependence modulo $\lambda^5$. At order zero the comparison operations preserve the class of functions vanishing on $T=0$. Yaw rotates the velocities and offset operations leave them fixed. A single order-one comparison action on an order-three insertion lands in that class, and later order-zero operations keep it there. A second order-one action would be beyond the cutoff. Thus the term vanishes after restriction, including under subsequent comparison brackets. This reasoning applies **before** setting $T=0$. The order-three charge-one term also vanishes since $\sum w_i b_i h_i=0$.
2. **A nonzero coefficient.** Contract the paper’s [third tensor moment](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L2710-L2727) with the polynomial $Q_+(H-4z^2)$. The common leading coefficient of $U$ in the negative pulled generator is
$$
R_{\rm turn}^{9/2}\big[-(3/16)C_3 r_+(1-5r_3^2)+o(1)\big].
$$
   The light outer mass makes $C_3\ne0$. Horizontal projection alone would not exclude the new blind cone. The near-planar choice does. [The uniform comparison](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L7261-L7311) uses fixed cubic degree, the same reset entry and the same time interval. It applies componentwise to this fixed tensor contraction.
3. **Why the leading signal survives the words.** At the one insertion just isolated, [comparison brackets and lifts](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L7218-L7241) rotate $U$ with charge one and act on the internal coefficient. They do not generate a second unknown exterior factor. The [initial positive-offset bound](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L6854-L6863) holds for every fixed Taylor coefficient. Projecting onto a fixed yaw frequency preserves the bound. To bound its multiplier one can evaluate the contrast between the two test skies $t=1,0$, whose $U$ difference is $-24$. In the [command reductions](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L8108-L8196) a standard offset bracket has its cost paid by the comparison action. A base bracket producing offsets gains $S_h/l$, and a pure yaw costs $O(\sigma)$ times a fixed frequency. The power budget uses cubic degree for the size and frequency one for yaw. [Endpoint differences](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L8180-L8196) cancel the common leading coefficient, while the linear sum averages the $o(1)$ errors before estimating them. Thus the positive-degree saving goes from $.035A$ to $.030A$ as in that argument. In [the final frame and blank](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L9505-L9557), a closed nominal word adds the degree-zero contributions with the same sign. The retained $.025A$ saving before division by $S_h/s_c$ gives the same $1.98A$ upper exponent. With $C_D,C_f$ now the order-four, charge-one multipliers of $U$ in $D/s_c,f$, the consequences used here are $|C_D|/n_D\gtrsim R_{\rm turn}^{9/2}$ and $|C_f|\lesssim L^{1.98A}$. This passage through the reductions is the main step for independent review.
4. **Noncancellation.** Put $\gamma=C_f-(\partial_j f_0)C_D/\Delta$. By [CH1 and CH2](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L9410-L9429) and the [same scale comparison as CI1](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L10281-L10306), the second term has magnitude at least a constant times $L^{1.99A}$. Hence $\gamma$ cannot vanish for large $L$. At fixed charge $m\ne0$, the first derivative has the two contributions $im\Delta C_f$ and $-im(\partial_j f_0)C_D$. Further derivatives multiply by $im\Delta$ through this order because $\mathcal D_0 f_0=0$ and the order-one transport vanishes. At charge zero both contributions vanish. The third harmonic cancels between skies because their high moments agree. This leaves the first and second harmonics in the contrast. The [analytic disk estimates](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L9620-L9655) bound the remainder by $O_A(\lambda^5)$ with a fixed number of normalized derivatives.

## 4. Four derivatives, two numbers

Let $Y_j$ be the difference of $\mathcal D^j f$ from its predicted $t=0$ value at common calibration. Combine them as

$$
P=\left(\frac{Y_3+4\Delta^2Y_1}{3\Delta^2},
         \frac{Y_4+4\Delta^2Y_2}{3\Delta^2}\right).
$$

On a pure yaw mode the multiplier of the extra factor is $(4-m^2)/3$. It keeps the first frequency and kills the second. The underlying derivatives already kill constants. The two numbers measure both phases, so the phase cannot hide a nonzero first harmonic. Specifically the leading vector is

$$
2\lambda^4 (U(t)-U(0))
\left(\Re(i\Delta\gamma),\Re(-\Delta^2\gamma)\right).
$$

The paper [permits these derivatives even at zero velocity](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L9580-L9593). Using the [internal estimate](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L10237-L10267) changes the normalized parameters by $O_A(\lambda^3)$. Positive derivatives start at order three, so evaluating the baselines at that estimate costs only $O_A(\lambda^6)$. The same substitution into the filter factors is harmless since $\Delta^{-1}=L^{O(A)}$. [Prediction](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L9637-L9665) uses auxiliary cleared inputs. It does not require flying two extra skies.

Compute $V$ from the predicted $t=1$ versus $t=0$ contrast with the same filter. Then $\|V\|\gtrsim\lambda^4 L^{-O(A)}$, $P=t^2V+O_A(\lambda^5)$ and

$$
\widehat{t^2}=\langle P,V\rangle/\|V\|^2=t^2+O_A(\lambda).
$$

This calculation needs errors small compared with the fourth-order signal. With uncontrolled noise or near a blind cone the division can be unusable. Two derivatives alone cannot reject an arbitrary second harmonic, as $\cos\theta-\cos(2\theta)/4$ demonstrates at zero. This is a control on the filter design, no assertion of minimality for the physical family.

**Exact separation on a patch.** On smaller buffered interiors the estimates above hold also in first derivatives by the paper’s analytic bounds. Differentiating the quotient costs only $L^{O(A)}$ after canceling the common $\lambda^4$ in both vectors. On a convex patch with $1/4\le t\le1$, the computed pair $(\widehat{\bar\alpha},\widehat{t^2})$ therefore differs from $(\bar\alpha,t^2)$ by errors of Lipschitz constant at most $1/8$ each in the sum norm, for sufficiently large $L$. If the parameter displacements are $a,b$ and the computed displacements $x,y$, then $a\le x+(a+b)/8$ and $(t+s)b\le y+(a+b)/8$. Consequently $a+b\le4(x+y)$. Same exact readings force the same parameters. We do not infer this uniform inverse at $t=0$.

## 5. Control for a changing mass scale

Changing the test parameter can change the total exterior mass. As a separate check keep even the unordered mass list fixed. Start with real nodes $(1,2)$ and weights $(1,2)$. Use heights $(0,8/3)$ in one sky and $(4/3,0)$ in the other. Append to each site $(b,w,h)$ its partner $(3b,w/9,-3h)$ in each sky. Each pair cancels its quadratic first harmonic. The base masses are $1,3/5$ in opposite orders, the appended ones are those masses divided by 27. The high readings still agree, yet the differences in $A_{\rm sum}$ and $U$ are $-112/9$ and $-1280/3$. The same first-harmonic contrast applies. This comparison allows masses to change node assignments.

The [three-site obstruction](SHARPNESS.md) shows why this special case matters. Even the complete nonconstant static angular data through cubic degree can miss the mean for three sites.

**Where to challenge the argument.** Check step 3 against every frame and offset operation in the paper. A surviving same-order term of charge one with another exterior dependence, or cancellation of the common cubic multiplier, would defeat this reader. The static theorem, raw-slot contraction and exact filter identities stand separately. No full nonlinear encounter was simulated or formalized here.
