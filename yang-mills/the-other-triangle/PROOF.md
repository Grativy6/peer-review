# Why the other route helps

[Overview](README.md) · [Wilson application](WILSON.md) · [Controls and prior work](SCOPE.md) · [Replay](VERIFY.md)

## 1. A static comparison on one adjacent pair

Let $M$ be a compact connected smooth manifold without boundary, isometrically embedded by $\Phi$ in a real Euclidean space of dimension $d$. Give it a smooth strictly positive finite measure $\mu$. For $\beta>0$, let $p_s$ be the Gaussian kernel with covariance $(s/\beta)I$. Consider the pair law

$$
Q(dx,dy)=Z^{-1}p_1(\Phi y-\Phi x)\,\mu(dx)\mu(dy).
$$

Write $\rho$ for either marginal, $T f(x)=\mathbb E[f(Y)\mid X=x]$ and $X,Y$ for the two coordinates. Let $f$ be smooth, real and centered under $\rho$. Set

$$
N=\mathbb E f(X)^2,\qquad r=\mathbb E[f(X)f(Y)],\qquad y_2=\|Tf\|_\rho^2 .
$$

Then $r^2\le Ny_2$. In this note $r$ is an unnormalized pairing. Divide by $N$ only for a nonzero signal. The target inequality is

$$
\boxed{\quad r\le \frac{\beta C}{1+\beta C}\,N.\quad} \tag{1}
$$

One sufficient choice of $C$ is the Poincaré constant of $Q$ for the product metric, in the convention $\operatorname{Var}_Q G\le C\,\mathbb E_Q\|\nabla G\|^2$. In fact we need that inequality for **one specified symmetric function** $G=H_f$ below. If $f$ is invariant and the same group acts isometrically on both endpoints by an orthogonal action in the embedding preserving $\mu$, only simultaneous-invariant functions are needed. The case $r\le0$ is immediate. Henceforth $r>0$.

## 2. Insert a Gaussian point

For $0<t<1$ let

$$
Z_t=(1-t)\Phi X+t\Phi Y+\sqrt{t(1-t)/\beta}\,\xi,\qquad
\xi\sim\mathcal N(0,I)
$$

independently of the pair. The joint law of $X,Z_t,Y$ has factors $p_t(z-\Phi x)p_{1-t}(\Phi y-z)$ against $\mu(dx)\,dz\,\mu(dy)/Z$. This follows by completing the square, including the Gaussian normalizers. In particular $X,Y$ are independent **conditional on** $Z_t$. We used no assertion that $X$ and $Y$ were independent to begin with.

For the Gaussian convolutions, use

$$
a_t(z)=\int p_t(z-\Phi x)d\mu(x),\quad
v_t(z)=\int f(x)p_t(z-\Phi x)d\mu(x),\quad b_t=a_{1-t}.
$$

The density of $Z_t$ is $a_tb_t/Z$. Define the posterior $h_t=v_t/a_t=\mathbb E[f(X)\mid Z_t]$ and two scalar quantities

$$
A_t=\mathbb E h_t(Z_t)^2,\qquad E_t=\mathbb E|\nabla h_t(Z_t)|^2.
$$

The gradient in $E_t$ is the ambient Euclidean gradient. The identities we need are

$$
A_0=N,\qquad A_1=y_2,\qquad A'_t=-E_t/\beta.\tag{2}
$$

To check the derivative let $w=v^2/a$. Both $a,v$ solve the forward heat equation with diffusivity $1/(2\beta)$ and $b$ solves its backward counterpart. Product differentiation gives $2\beta\partial_t(wb)=b\Delta w-w\Delta b-2ab|\nabla h|^2$. The first two terms are a divergence. On any compact subinterval of $(0,1)$, derivatives of the Gaussian kernels through second order divided by the corresponding positive kernel are bounded by a polynomial in $|z|$, uniformly over the compact support. The same bounds for the convolutions, using $\|f\|_\infty$, justify differentiation under the integral, and Gaussian tails kill the boundary term. Divide by $2\beta Z$.

As $t\downarrow0$, $Z_t$ tends to $\Phi X$. A bounded continuous extension of $f$ off the compact embedded manifold gives an estimator whose mean square error tends to zero. Conditional expectation does at least as well. As $t\uparrow1$, $h_t(Z_t)$ tends to $h_1(\Phi Y)=Tf(Y)$ by continuity and bounded convergence. This proves endpoint continuity and justifies the improper integrals of the nonnegative energy by (2). This construction uses a finite measure on a submanifold. A formula for everywhere positive Euclidean endpoint densities alone would have missed this requirement.

## 3. Read both orders

Put $g_t(x,y)=\mathbb E_\xi h_t((1-t)\Phi x+t\Phi y+\sqrt{t(1-t)/\beta}\xi)$ and $G_t=(g_t(x,y)+g_t(y,x))/2$. All are centered under $Q$. The two scalar pairings of $g_t$ are

$$
\mathbb E[f(X)g_t(X,Y)]=A_t,\qquad
\mathbb E[f(Y)g_t(X,Y)]=r .
$$

The first is the conditional-mean identity. For the second, condition on $Z_t$ and use conditional independence. Reversibility then yields

$$
\mathbb E_Q[(f(X)+f(Y))G_t]=A_t+r. \tag{3}
$$

Now differentiate $G_t$ on the product manifold. Use the same noise for the two integrands. At a fixed pair and noise write $u,v$ for the two ambient gradients of $h_t$, one per order. Before projection onto the two tangent spaces the gradients are half of $(1-t)u+tv$ and $tu+(1-t)v$. The saving is an exact square,

$$
\|(1-t)u+tv\|^2+\|tu+(1-t)v\|^2
=\|u\|^2+\|v\|^2-2t(1-t)\|u-v\|^2.
$$

The two ambient spaces have been identified by the embedding. No identification of tangent spaces at distinct group elements is required. Tangential projection and noise averaging can only reduce squared norm. Exchange the endpoints in the second term of the expectation to get

$$
2\,\mathbb E_Q\|\nabla G_t\|^2\le E_t.\tag{4}
$$

With one order the corresponding coefficient is $(1-t)^2+t^2$. The gain in (4) uses the actual reversed evaluation. No independent second sample is required.

## 4. Pay once

Integrate after normalizing the common pairing,

$$
H_f=\int_0^1 \frac{G_t}{A_t+r}\,dt .
$$

This integral exists in the first-order Sobolev space of the pair. The functions are bounded by $\|f\|_\infty/r$. The squared gradient bound (4) and (2) give integrability, with strong measurability from interior smoothness. Equivalently integrate first on compact subintervals and use Cauchy–Schwarz on the omitted intervals. The derivative commutes with this integral in the weak sense. Equation (3), Cauchy–Schwarz and Jensen give

$$
\begin{aligned}
1&=\mathbb E_Q[(f(X)+f(Y))H_f],\\
1&\le 2(N+r)\,\operatorname{Var}_Q H_f,\\
2\,\mathbb E_Q\|\nabla H_f\|^2
 &\le\int_0^1 \frac{E_t}{(A_t+r)^2}\,dt
 =\beta\left(\frac1{y_2+r}-\frac1{N+r}\right).
\end{aligned}
$$

Consequently the single inequality $\operatorname{Var}_Q H_f\le C\,\mathbb E_Q\|\nabla H_f\|^2$ gives

$$
(1+\beta C)(y_2+r)\le\beta C(N+r).\tag{5}
$$

Multiply by $N$, use $r^2\le Ny_2$ and cancel $N+r>0$ to obtain (1). This also proves the estimate for a mode of a fixed cutoff without knowing the rest of its spectrum. For complex targets either apply both inequalities to the real and imaginary parts with a common constant or use their real direct sum, including both coordinates in $N,r,A,E$.

## 5. A comparison with the single route

The single-route calculation is useful for checking both the factor two and what we have assumed. Here require a Poincaré bound also on the unsymmetrized functions $g_t$. Write $B=\beta C$. Gaussian conditional variance and the variance of the conditional mean give

$$
A_t\le \big[t(1-t)+B((1-t)^2+t^2)\big]\,(-A'_t)=D_t(-A'_t).
$$

The noise term uses the Poincaré constant $t(1-t)/\beta$ of the conditional Gaussian. The other term differentiates with respect to the two endpoints without symmetrizing. The average of $D_t$ is $L=(1+4B)/6$. Since $1/D_t\ge2/L-D_t/L^2$, an integrating factor gives $y_2\le N e^{-1/L}$ and $r\le N e^{-3/(1+4B)}$. [Across](Across.lean) handles zero endpoints without logarithms. The [control](SCOPE.md) compares this particular tangent estimate with (1). The stronger two-route result can be used with only the one averaged test, an advantage even if one could integrate the single-route bound exactly.

## 6. Status

The differential, disintegration, regularity and geometric steps are hand arguments. The Lean client checks the gradient identity, the normalized integral comparison for Hilbert-valued data, (5), the scalar cancellation and later spectral steps under explicit analytic inputs. See [exact coverage](VERIFY.md). The proof gives no prescribed size for the static cost on the continuum trajectory.
