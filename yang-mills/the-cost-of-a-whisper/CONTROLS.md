# Ways to fool a clock

[Open Between ticks](https://grativy6.github.io/peer-review/yang-mills/the-cost-of-a-whisper/explore.html) · [Proof](PROOF.md) · [Verification](VERIFY.md)

## 1. Any finite list of whole seconds

At a spectral node $0<x<1$, a weight $w$ contributes $w x^t$ to the return. This is realized by a nonnegative self-adjoint Hamiltonian diagonal with energy $-\log x$ and vector coordinate $\sqrt w$. Add a separate vacuum of energy zero. The finite examples here are synthetic.

Choose $M\ge1$ and distinct nodes $0<x_1<\cdots<x_{M+1}<1$. Let $l_j$ denote their cardinal interpolation polynomials. Write $a=1/q$ and $h=2^{-q}<x_1$. The reference masses and the competitor are

$$
\alpha=\left(\sum_j\max(l_j(0),0)\right)^{-1},\qquad
p_j=\alpha\max(l_j(0),0),\qquad
p'_j=p_j-\alpha l_j(h),\quad p'_h=\alpha.
$$

Each $l_j(h)$ has the sign of $l_j(0)$ and no larger absolute value, by its product formula. Thus all masses are nonnegative. Interpolation of $1,x,\ldots,x^M$ shows that both total masses are one and the returns agree at every one of those integer times. Their next difference, competitor minus reference, is $\alpha\prod_j(h-x_j)$. This is the monic interpolation error and it cannot vanish.

The reference is fixed as $q$ grows. In the second family the new component halves **every fine tick**. Its contribution alone to the squared norm of the change in a tick is $\alpha/4$. Even exact agreement on any prescribed finite initial list leaves room for such behavior. There is a different construction for each list. A finite selection of whole seconds lies in some such initial list.

For $x_j=j/(2M+2)$ one gets $\alpha=2^{-M}$ by the binomial formula. Move just $x_1$ toward zero. For fixed $M$ the other coefficients at zero tend to zero and the first tends to one. Hence the hidden share can approach one. Keep $q$ large enough for $h<x_1$. The opening example uses $M=8$, $q=32$ and divides the first node by 1,024. The hidden starting weight is about 84.32%. The signals at $1/32$ are about 0.7702 and 0.5717. Their first unequal whole second is nine.

This example has a positive energy floor in both families. Fast losses and slow modes concern opposite ends of the spectrum.

## 2. Lose the time-zero reading

At each cutoff append an orthogonal unit component with fine eigenvalue $1/2$. Its contribution at every fixed positive separation tends to zero, including every positive rational. At zero it contributes one. Its one-tick change has norm $1/2$. This explains the role of the original norm in the shrinking-time theorem. Matching at positive times may still suffice for a test of continuum decay.

## 3. Two times and the wrong comparison

Let the reference return at one be $u=1/4$. Mix the nodes $h=2^{-q}$ and $v=1/2$ with weights $(v-u)/(v-h)$ and its complement for $q>2$. Time zero and time one agree exactly. With companion four times the target the reference defect is zero. The mixed and doubled experiment on the competitor gives $16(u-h)(v-u)>0$. Also, flipping a companion's sign leaves every individual autocorrelation unchanged but can turn a zero defect into four. Do not replace the mixed term with a separate autocorrelation.

For a separate limit check, take a vacuum and two centered modes with one-unit eigenvalues $1/2$ and $e^{-1/j}$ at cutoff $j$. Match the one-dimensional continuum complement of energy $\log 2$ using only the first mode. The matched returns are exact and the extra lattice energies go to zero. This is why a continuum criterion cannot be promoted to a gap uniform over all microscopic vectors.

## 4. Turn up the gain

This develops [the earlier two-sign example](https://github.com/Grativy6/peer-review/blob/56c07eef3e0e68046b8005f3a4c09b05cabc8641/yang-mills/the-quiet-grid/LIMITS.md). Put $a=1/j$, $\rho=2^{-j}$, $k=\rho^2$, $\lambda=1-a^2$ for $j\ge2$. Take signs $U,V$ with stationary weights $(1+\rho uv)/4$. On their four states let

$$
T(s,t)=k\mathbf1_{s=t}+[1-k+(\lambda-k)uu']\,\pi(t).
$$

The rows sum to one and detailed balance holds. The smallest bracket is $1-\lambda>0$. The eigenvalues are $1,\lambda,k,k$. The observed sign obeys $TV=\rho(\lambda-k)U+kV$. Hence

$$
F(V_0,V_1)=\frac{V_1-kV_0}{\rho(\lambda-k)},\qquad
\mathbb E[F\mid U_0,V_0]=U_0 .
$$

This recovers a unit direction whose physical decay rate $-\log(1-a^2)/a$ tends to zero. Its exact least squared raw cost, among all functions of these two visible readings recovering $U_0$, is

$$
\frac{1+k^2-2k(\rho^2\lambda+(1-\rho^2)k)}{\rho^2(\lambda-k)^2}.
$$

Indeed the joint law is unchanged by simultaneous sign reversal. Taking just the odd part preserves recovery and removes an orthogonal even part. Odd functions of two signs have the form $bV_0+cV_1$. Both coefficients are forced by the conditional mean, since $\rho(\lambda-k)>0$. The displayed second moment uses $\mathbb E V_0V_1=\rho^2\lambda+(1-\rho^2)k$. The norm grows like $2^j$. This demonstrates the danger of ignoring the price of a representation. It does not construct a Wilson slow mode.
