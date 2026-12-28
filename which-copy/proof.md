# What the extra copy changes

[Review](README.md) · [Try the controls](https://grativy6.github.io/peer-review/which-copy/explore.html) · [Replay](VERIFY.md)

Write the reading as $\operatorname{Re}\langle Ax,y\rangle$, linear in the first variable as in the [paper](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex#L41-L48). Mathlib writes the same scalar with $y$ first. The absolute value estimates below also apply before taking real parts.

## 1. The same on the old space

Let $J$ embed $K$ into $K^D$ by placing $v/\sqrt2$ in each end slot. Set $P=JJ^*$, the projection onto the old space. For an operator $A$ on $K$, define

$$
R=A\otimes I,\qquad Z=JAJ^*.
$$

Here $R$ acts separately in every slot, as in [§4](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex#L92-L95). The compression $Z$ acts as zero on the orthogonal complement. Both satisfy $RJ=ZJ=JA$. Moreover $R^*J=JA^*$, so $R$ also preserves the orthogonal complement. Thus

$$
R-Z=R(I-P)=(I-P)R(I-P).
$$

Since $\|R\|=\|A\|$, we get $\|R-Z\|\le\|A\|$. For the reverse inequality put an arbitrary $u$ in an interior slot. It lies in the orthogonal complement and the difference sends it to $Au$ in that slot. Taking the supremum gives equality for $D\ge3$. The [Lean comparison](Copies.lean) uses Anthropic’s [actual slot maps](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Slots.lean#L31-L92). Its parameter $d$ gives $D=d+1$.

Write $r_x=\|(I-P)x\|$ and $r_y=\|(I-P)y\|$. Cauchy–Schwarz now gives

$$
|\langle (R-Z)x,y\rangle|\le\|A\|r_xr_y.
$$

The first slider panel attains equality. If $U$ is the shift along a chain of three orthonormal vectors then $A=U^2$ sends the first to the third. It even fits the finite ideal in §2, since $A=4t^2$ for the cyclic block $t=U/2$. For the two active copies take the image of $J$ and one interior slot. All other directions may be ignored.

**A boundary test.** Agreement on the old space alone does not imply a product bound. Let $e_i$ be the old directions and $f_i$ the extra ones. Compare the zero map with the square of the shift $f_1\mapsto f_2\mapsto e_3\mapsto0$, zero on the remaining basis vectors. Both vanish on the old space. For $x=(4e_1+3f_1)/5$ and $y=e_3$, the discrepancy is $3/5$ although $r_y=0$. This is the second panel. It tests a weaker hypothesis, without asserting that these maps arise as a stage of Claude’s tower.

## 2. Why the difference survives the limit

In the paper’s concrete realization write $\widehat T_N$ for the repeated extension and $Z_N$ for the zero extension of the **same** finite $T_N$. The old space reduces the repeated extension on every later level, hence by density on the completion. The upper estimate above applies, and one interior slot at the very next level already certifies the lower estimate. Consequently

$$
\|\widehat T_N-Z_N\|=\|T_N\|,\qquad
\big|\|T-Z_N\|-\|T\|\big|\le 2\|T-\widehat T_N\|\longrightarrow 0.
$$

The second inequality is the reverse triangle inequality twice, using $\|\widehat T_N\|=\|T_N\|$. For each fixed vector $x$, however,

$$
\|(T-Z_N)x\|
\le \|T-\widehat T_N\|\|x\|+\|T_N\|\|(I-P_N)x\|\longrightarrow 0.
$$

Thus the zero extensions converge strongly while their norm distance to the limit tends to $\|T\|$, which is positive for an operator satisfying Theorem 1.1. At each level a *different* test vector can live entirely in the next unused slot. This argument compares the two extensions within one construction. It makes no identification between separate choices of towers.

For the finite tests $A_N=q_N(T_N)$ chosen in [§5, Fibers and Splitting](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex#L102-L107), an even more direct caution applies. With $n\ge1$ fixed, $\|A_N\|\ge\mu_n/2-\rho_N$ by the positive reading on vectors of norm at most one. Since $q_N(0)=0$, $q_N(Z_N)$ is the zero extension of $A_N$. Equations (1) and (4) bound $\|q_N(T)-\widehat A_N\|$ by $\gamma_{N+1}$. So

$$
\|q_N(T)-q_N(Z_N)\|\ge \mu_n/2-\rho_N-\gamma_{N+1}\ge3\mu_n/8.
$$

The last inequality uses the sum below. This holds whenever the indicated finite tests are chosen with that reading. One cannot substitute the zero extension in the paper’s full norm estimate. The published Lean proof uses a restricted estimate, just as [F1](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/DEVIATIONS.md#L75-L85) explains.

Section 2 here is a written consequence of the paper’s repeated construction. The Lean files verify the finite extension identities and the alternate ending below. They do not build the infinite repeated extension.

## One tail is enough

The paper’s estimate charges $r_x+r_y$ at level $N$. [R6](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/DEVIATIONS.md#L54-L60) explains the published Lean charge $2(r_x+r_y)$. Here is a bound using only $r_x$, without constructing $\widehat A_N$ and without first assuming an invariant subspace exists.

**Set the base.** Let $x,y$ be unit vectors within $1/8$ of $K_b$, set $n=b+1$, $N=n+k$, and $\mu=\mu_n$. Write $J=J_N$, $v=J^*x$, $w=J^*y$. The published [fibers](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Tower.lean#L412-L416) and [splitting](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Tower.lean#L374-L376) give a finite map $C$ and a contraction $A\in T_N^2\mathbb C[T_N]$ satisfying

$$
\operatorname{Re}\langle Cv,w\rangle\ge\mu/2,\qquad
\|A-C\|\le\rho_N=\sum_{n<m\le N}\gamma_m.
$$

**Normalize before comparing.** Use the [coefficient bound](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Blocks.lean#L52-L64) to write $A=q(T_N)$, $q=z^2p$, with $\ell(q)=\sum_i i|q_i|\le2L_N$. Set $Q=q(T)$ and $e=2\ell(q)\tau_{N+1}$. The [actual Lean hypotheses](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Limit.lean#L341-L345) give

$$
\|QJ-JA\|\le e,\quad \|Q\|\le1+e,\quad 0\le e\le4L_N\tau_{N+1}=\gamma_{N+1}/6.
$$

Set $B=Q/(1+e)$. This is still a polynomial divisible by $T^2$, in the sense that $B=T^2p_1(T)$ for some polynomial $p_1$. It is a contraction and $\|Q-B\|=e\|B\|\le e$. Hence $\|BJ-JA\|\le2e$.

**Compare output vectors first.** The exact equality $\langle JCv,y\rangle=\langle Cv,w\rangle$ removes any need to estimate the discarded part of $y$. In fact

$$
\begin{aligned}
\|Bx-JCv\|
&\le \|B(x-Jv)\|+\|(BJ-JA)v\|+\|J(A-C)v\|\\
&\le r_x+\gamma_{N+1}/3+\rho_N.
\end{aligned}
$$

This needs no assertion that $B$ preserves the orthogonal complement. The finite comparison vector $JCv$ itself lies in the old space.

**Keep the starting index.** For $m>n$, [the construction](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex#L88-L91) gives $\gamma_m\le2^{-m-2}\mu_n$. Since $n\ge1$, $\rho_N+\gamma_{N+1}\le2^{-n-2}\mu_n\le\mu_n/8$. Therefore our [Lean witness](OneTail.lean#L105-L136) satisfies

$$
\boxed{\quad B\in T^2\mathbb C[T],\quad \|B\|\le1,\quad
\operatorname{Re}\langle Bx,y\rangle\ge3\mu_n/8-\|x-P_Nx\|.\quad}
$$

For each fixed $b$ and admissible input, a single later level with $r_x\le\mu_n/8$ suffices for all targets within $1/8$ of $K_b$. The lower bound is then $\mu_n/4$. The polynomial can depend on the target. No common degree, global positive constant, or optimality of $3/8$ is asserted.

**Finish.** For arbitrary unit $x,y$, first choose a common base by density. The bound gives a positive reading. If a proper nonzero closed invariant space existed, one could put $x$ in it and $y$ in its orthogonal complement. Every polynomial in $T$ would give zero. [Client.lean](Client.lean) carries this contradiction to Claude’s public statement on $\ell^2$.
