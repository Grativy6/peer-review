# The measurement recipe

[Overview](README.md) · [Retained rate](BRIDGE.md) · [Two-time test](TWO.md)

## The probe family

Start on a finite periodic cubic lattice of spatial side $N\ge2$. Let $M=3N^3$ be its number of positively oriented spatial links. The source uses a faithful, finite-dimensional unitary representation of a compact group and the real trace divided by representation dimension. We follow the open-time Wilson transfer convention of [Appendix C](https://arxiv.org/pdf/2612.30552v1#page=79) and the actual code in revision 146.

For slices $x,y$, write $b(x)$ for the spatial potential and $s(x,y)$ for the sum over links of the normalized real trace of the relative group element. Then $|s|\le M$. Suppressing a common positive factor, the raw kernel is

$$
K(x,y)=e^{-b(x)/2}e^{\beta s(x,y)}e^{-b(y)/2}.
$$

The authors take the shifted variable $z=\beta(M+s)$, so $0\le z\le B=2\beta M$. Replace $e^z$ by $T_n(z)=\sum_{j=0}^{n-1}z^j/j!$, retaining the factor $e^{-\beta M}$ outside. For each configuration $x$, take the conjugate row $K_n(x,\cdot)$ and project into the gauge-invariant space. Include the vacuum $\omega$ and take the linear span $L$. Let $P$ be its orthogonal projection. In the trial version use a unit trial $p$ instead of $\omega$ to define the span.

Although the rows are indexed by continuously many configurations, polynomial expansion into products of finitely many representation coefficients makes this space finite dimensional. A spanning subset can be orthonormalized. In the normalized transfer $S$, the measured matrix is made of $\langle e_i,S e_j\rangle$ on that basis. Centered tests exclude the vacuum. In raw matrix calculations use [the trial test](TrialProbe.lean). If using matrix elements in a dependent generating list, keep the Gram matrix on both sides of the inequality, or first quotient by its null space.

The ground-state transform identifies wavefunctions in Haar space with observables in stationary probability. To turn a wavefunction $v$ into a slice observable one uses $v/\omega$ with the actual strictly positive vacuum. No claim of efficient vacuum preparation, exact high-dimensional integration or a ready-made laboratory meter is implicit in the row construction.

## Set the degree for an error allowance

Choose $\epsilon=am/2$ for the one-rate theorem, or another positive tolerance for a separate approximation. The authors' relative-error route requires $\exp(B)\le \epsilon 2^n$. The following extension is proved in [Tilt.lean](Tilt.lean) and applied to their exact complex slab in [WilsonTilt.lean](WilsonTilt.lean).

For any $q\ge1$, the terms of order at least $n$ satisfy $q^n z^j\le(qz)^j$. Therefore

$$
0\le e^z-T_n(z)\le e^z e^{(q-1)B}q^{-n}.
$$

The new criterion asks for **some** $q\ge1$ with $\exp((q-1)B)\le\epsilon q^n$. Taking $q=2$ recovers every original degree. For $n\ge B>0$, the best choice in this family is $q=n/B$, and the condition is equivalent to

$$
n\log(n/B)-n+B\ge\log(1/\epsilon).
$$

An easy sufficient cutoff, using $n\log(n/B)-n+B\ge(\sqrt n-\sqrt B)^2$, is

$$
n\ge \big(\sqrt B+\sqrt{\log(1/\epsilon)}\big)^2.
$$

There is a reverse check. If $0<n<B$, multiply the first $n$ terms at $B$ by $q^n$ for $q=n/B<1$. This yields $q^n T_n(B)\le e^{qB}$. If $T_n(B)\ge(1-\epsilon)e^B$, then necessarily

$$
\sqrt n\ \ge\ \sqrt B-\sqrt{-\log(1-\epsilon)}.
$$

The largest argument really occurs at $x=y$. This lower bound concerns the same uniform pointwise relative Taylor requirement. It does not bound the number of sensors needed in other designs. A negative right side is vacuous and must not be squared.

For $N=256$, $\beta=\log 256$, $a=1/16$ and $m=1$, the old degree is 805,306,373. The new sufficient degree is 558,283,810. The necessary minimum from the reverse check is 558,187,419. Here “degree” means the first omitted order. The script [checks.py](checks.py) encloses the logarithms and square roots using rationals. This demonstration is an illustrative scaling choice, not a calibrated renormalization trajectory. A reduction in degree does not predict the same percentage reduction in work.

## What the cutoff guarantees

The release's relative kernel comparison and row-discard theorem give

$$
\|S y\|\le\epsilon\|y\|\qquad(y\perp L).
$$

Our client obtains it for the new criterion using the same vacuum and Hamiltonian before choosing the target and degree. This holds with no assumption that the physical gap is positive uniformly in the family.

Let $P_E$ be the Hamiltonian spectral projection through energy $E$. By the spectral theorem,
$\|P_E y\|\le e^{aE}\|S y\|$. If $P_E v=v$ and $y=(I-P)v$, then

$$
\|y\|^2=\operatorname{Re}\langle v,P_E y\rangle
\le\|v\|e^{aE}\epsilon\|y\|.
$$

This proves the whole-band bound, including the zero-error case. [LowWindow.lean](LowWindow.lean) uses the authors' spectral projections and finite energy measure. [BandLimit.lean](BandLimit.lean) handles changing Hilbert spaces and proves uniform capture of the band and preservation of centering in the approximation as $a\to0$.

The guarantee is for the **projection onto the whole span**. A basis of a growing space may spread a unit signal over many small coefficients. No individual preselected coefficient is promised large. The user must also have access to the chosen matrix elements with enough accuracy for the task.

## If we want one probe

Within $L\cap\omega^\perp$, maximize the one-step Rayleigh return over unit vectors. This is an ordinary finite Hermitian eigenproblem once the basis and measurements are known. For any centered unit input $v$ with return $s>\epsilon$, write $x=Pv$ and $y=v-x$. The hypothesis implies $x\ne0$. Positive-form Cauchy–Schwarz gives

$$
s\le \sqrt{s\,R(x)}+\epsilon\|y\|,
\qquad R(x)=\operatorname{Re}\langle x,Sx\rangle .
$$

Apply ordinary Cauchy–Schwarz to the two components with lengths $\|x\|,\|y\|$. It follows that $s^2\le s R(x)/\|x\|^2+\epsilon^2$. Thus **the same maximizer** $p$ satisfies

$$
R(p)\ge s-\epsilon^2/s
$$

for every such input. [BestProbe.one_probe](BestProbe.lean) proves existence with an explicit slow-witness premise, including the finite-dimensional attainment step.

### From an observed return to a guaranteed low-energy signal

For a centered unit probe $p$ let $w_E$ be the squared norm of its projection into energies $[0,E]$. The transfer is at most one below that ceiling and at most $e^{-aE}$ above it. Therefore

$$
\frac{1-e^{-aE}}a(1-w_E)\le\mathcal E_a(p).
$$

Now suppose **some** centered unit vector, even one outside the retained space, has $\mathcal E_a(v)\le C$ and $aC\le1/2$. The optimally chosen probe in the finite space has $\mathcal E_a(p)\le C+a m^2/2$, since $s\ge1-aC\ge1/2$ and $\epsilon=am/2$. The same selected probe works at all ceilings. At fixed $E>C$,

$$
w_E\ \ge\ 1-\frac{C+a m^2/2}{(1-e^{-aE})/a},\qquad
\liminf w_E\ \ge\ 1-C/E.
$$

The limit assumes the slow-witness premise along the family and fixed physical targets. Equivalently every strictly smaller fraction is eventually exceeded. [Signal.lean](Signal.lean) verifies the spectral estimate, finite optimization consequence and eventual lower bound. In particular if $C=1$ and $E=3$, every fraction strictly below two thirds is eventually exceeded. These numbers illustrate the hypothesis. No slow state was inferred merely from the ability to detect one.

### A sharper interpretation when the true edge is known

For a further interpretation, let the top centered transfer value be $\lambda=e^{-a g}>\epsilon$. On a finite lattice it is attained. The maximizing probe loses at most $\epsilon^2/\lambda$ of that return. If a fraction $w$ of its squared norm lies above energy $g+\Delta$, the spectral theorem bounds the return by $\lambda[1-w(1-e^{-a\Delta})]$. Hence

$$
 w\le\frac{\epsilon^2}{\lambda^2(1-e^{-a\Delta})}.
$$

For bounded $g$, fixed $\Delta>0$ and the stated $\epsilon=am/2$, this fraction tends to zero. This last spectral interpretation is a hand deduction. It concerns a neighborhood of the bottom. It does not select a distinguished vector within a degenerate bottom band. If no slow state is present, that fact itself requires evidence.

## What to bring to a measurement

A cutoff, a basis or an equivalent Gram representation, centering information or a trial witness, uncertainty for the actual matrix elements, and a record of which physical time a step represents. If the matrix is known only approximately, carry an operator error on the orthonormal centered space. An entrywise tolerance independent of matrix size is insufficient. With a certified operator-norm error $\eta$, add $\eta$ to the measured upper Rayleigh estimate before applying the cap. Any stronger claim needs a corresponding calibration.

