# A circle inside the annulus

[Review](README.md) · [Exact component check](check.py) · [Lean algebra](Tidal.lean)

**Question.** In the leading static two-mass field of [Paper I](https://zenodo.org/records/24798002), §3.6, printed pp. 10–11, and [Paper II](https://zenodo.org/records/24804406), §IV(c), p. 4, at which points of the stated open annulus does **every** timelike observer measure positive electric Weyl determinant?

**Answer.** Exactly the circle $\rho=d$. This is a statement about the leading tensor in the papers. The proof holds for each finite boost in that model. It gives no uniform error bound on a truncated spacetime expansion at unbounded rapidity.

## 1. Reconstructing the field

Set $G=c=1$. Two equal masses $m>0$ sit at $z=\pm d$, with $d>0$. On $z=0$, choose an orthonormal frame in the order radial, axial, azimuthal $(\rho,z,\phi)$. We use the papers' sign in which a single mass has radial tidal eigenvalue $-2m/r^3$. At leading static order the magnetic Weyl tensor vanishes. Each mass contributes

$$
\frac{m}{r^5}(r^2 I-3\mathbf r\mathbf r^T),\qquad
\mathbf r=(\rho,\pm d,0),\quad r^2=\rho^2+d^2.
$$

Reflection cancels the mixed components, so

$$
E=\frac{2m}{(\rho^2+d^2)^{5/2}}
\operatorname{diag}(d^2-2\rho^2,\ \rho^2-2d^2,\ \rho^2+d^2).
$$

The determinant agrees with I (31) and II (8). In the open annulus $d^2/2<\rho^2<2d^2$, drop the common positive prefactor and write $E=\operatorname{diag}(-a,-b,a+b)$, where $a=2\rho^2-d^2>0$ and $b=2d^2-\rho^2>0$.

## 2. One change of observer

Boost in the azimuthal direction. With $C=\cosh\eta$, $S=\sinh\eta$, the new time and azimuthal unit vectors are $u'=C e_0+S e_\phi$ and $e'_\phi=S e_0+C e_\phi$. In this diagonal, purely electric vacuum frame the Weyl tensor $W$ has $W_{i0i0}=E_i$ and $W_{ijij}=-E_k$ for distinct spatial indices. The latter follows by zero Ricci trace. Mixed time-space components with three spatial indices vanish.

Consequently $W_{\rho u'\rho u'}=C^2 E_\rho-S^2 E_z$ and $W_{z u' z u'}=C^2 E_z-S^2 E_\rho$. The bivector $e'_\phi\wedge u'$ is unchanged. All cross terms vanish. With $s=S^2$,

$$
E'=\operatorname{diag}(-a+s(b-a),\ -b+s(a-b),\ a+b).
$$

**Exact witness.** Set $\rho^2/d^2=5/4$ and divide out the same positive scale in both frames. In the new units $a=2$, $b=1$. Use $s=2$, so $v/c=\sqrt{2/3}$ and $\eta=\operatorname{arsinh}\sqrt2\approx1.1462$, inside the rapidity range reported in both papers.

| Observer | Radial | Axial | Azimuthal | $\det E$ |
| --- | ---: | ---: | ---: | ---: |
| Static | −2 | −1 | 3 | **6** |
| Boosted | −4 | 1 | 3 | **−12** |

The sign reversal is strict. Nearby choices also work. At this radius the crossing occurs at $s=1$, or $v^2/c^2=1/2$.

## 3. Why the complex invariant survives

In the same basis a complex orthogonal boost acts on $Q=E+iB$ by $Q'=O Q O^T$. The sign of $i$ can be reversed consistently. At the witness,

$$
O=\begin{pmatrix}\sqrt3&i\sqrt2&0\\-i\sqrt2&\sqrt3&0\\0&0&1\end{pmatrix},\qquad
Q'=\begin{pmatrix}-4&i\sqrt6&0\\i\sqrt6&1&0\\0&0&3\end{pmatrix}.
$$

$OO^T=I$ and $\det Q'=3(-4+6)=6$. But $\det(\operatorname{Re}Q')=3(-4)=-12$. For the definition and invariant spectrum see [Wylleman, Costa and Natário, §5.1, (61)–(63)](https://arxiv.org/pdf/2007.15384v2#page=14). They use $E-iH$, the conjugate convention. The electric result is the same.

The distinction gives a diagnostic for future tests. We do not know what the original sampler computed. Run this point explicitly and report the complex determinant and the determinant of the real part separately.

## 4. What survives for every observer

For the azimuthal family alone,

$$
\det E'=(a+b)\left[ab-(a-b)^2s(1+s)\right].
$$

Whenever $a\ne b$, any $\tanh^2\eta>\min(a,b)/\max(a,b)$ reverses the sign. This covers every radius in the open annulus except $\rho=d$.

At $\rho=d$, normalize to $Q=-I+3nn^T$ for the unit azimuthal vector $n$. Allow **any** proper Lorentz change of observer, with complex orthogonal representative $O$. Write $On=u+iv$ with real spatial vectors $u,v$. Orthogonality gives $u\cdot v=0$ and $|u|^2-|v|^2=1$. Hence

$$
E'=-I+3uu^T-3vv^T,\qquad
\operatorname{spec} E'=(2+3q,-1-3q,-1),\quad q=|v|^2.
$$

The formula includes $v=0$. The determinant is $2+9q+9q^2>0$. Thus the exceptional circle really is blocked for all observers at this order. A single such circle suffices to rule out a flat slice required to cover it in this static model. No result about an exact two-body solution is needed here.

## 5. The pointwise converse in II §IV(b)

There is a short answer to the question left open immediately after II (7). Work in the eigenbasis of a real symmetric trace-free $E$, with eigenvalues $e_1,e_2,e_3$. For real symmetric $K$, the vacuum condition $\sigma_2(K)=0$ turns the three equations into $e_i=-k_jk_k$ for cyclic $(i,j,k)$. Thus $\det E=-(\det K)^2$. If the determinant vanishes, one $k_i$ vanishes and $\sigma_2=0$ forces a second one to vanish. Then $E=0$.

Conversely, when $\det E<0$ take

$$
D=\sqrt{-\det E},\qquad K=-D E^{-1}.
$$

Direct substitution gives $-k_j k_k=e_i$ and $\sigma_2(K)=-\operatorname{tr}E=0$. Either overall sign works. For $E=0$, take $K=0$. This proves the precise pointwise criterion, **negative determinant or the zero tensor**. A nonzero pure type-N spectrum $(a,-a,0)$ still fails.

For the boosted witness one valid $K$ is $\operatorname{diag}(-3,12,4)/\sqrt{12}$ in normalized units. Its three values $k_i(k_j+k_k)$ are $(-4,1,3)$. This only solves the algebraic equations at one event. A field of normals, differential compatibility and a flat hypersurface remain separate requirements.

## 6. Two more applications of the distinction

**Static graph.** I §3.4 (25) is scalar. I §3.6 suggests the Gauss equation can be solved pointwise before a Codazzi obstruction appears. For a *time-symmetric vacuum* slice, the spatial Ricci tensor equals the electric tensor for its normal. A Euclidean hypersurface in four dimensions would have $\mathrm{Ric}=H L-L^2$ for real shape operator $L$ and $H=\operatorname{tr}L$. Scalar flatness gives $\sigma_2(L)=0$ again. At the positive-determinant static points, the full Gauss condition already fails algebraically. Solving the scalar equation alone cannot establish the claimed local embedding there. This observation is conditional on that time-symmetric target metric.

**Radiation mixed with a Coulomb tide.** II §IV(d) uses aligned eigenvalues $(\delta+A,\delta-A,-2\delta)$. In a fixed frame with $\delta,A>0$, the threshold $\delta>A$ is correct for this algebraic test. For the standard aligned example write $Q=\delta\,\mathrm{diag}(1,1,-2)+Aww^T$ with $w=(1,i,0)^T$. A longitudinal boost of the form in §3 sends $w$ to $e^{-\eta}w$ while preserving the Coulomb term. Take $A=2\delta$ and $\eta=\ln 2$. The wave amplitude becomes $\delta/2$ and the determinant changes from $6\delta^3$ to $-3\delta^3/2$. Specify the normal when comparing amplitudes. The pure type-N case above is stronger than the mixed-field statement.

## Scope of verification

The hand derivation supplies the observer transformation, the exceptional-circle argument and the geometric restrictions. The two executable files check smaller, explicit obligations. Neither checks the full Einstein equations or proves a global foliation theorem. Earlier related work is credited in II [9], [ADD-Attack's review of v9](https://github.com/ADD-Attack/mueller-v9-expanded). Its leading-order circle and the papers' entire open annulus are different claims. No priority claim is made.

