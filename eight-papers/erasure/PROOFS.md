# A question after erasure

[Puzzle](README.md) · [Interactive controls](https://grativy6.github.io/peer-review/eight-papers/erasure/explore.html) · [Replay](VERIFY.md)

## The exact question

Let $R$ be the retained observation and $T$ the requested answer. [APC-T01](https://github.com/Grativy6/PAL-Lean-Audit/blob/421a01dff3bc001271205942cf6a140dfdc8bdce/projects/APCI/APCILeanAudit/Interface.lean#L34-L73) identifies exact recovery on the reachable image with constancy of $T$ on the fibers of $R$. [APC-T03](https://github.com/Grativy6/PAL-Lean-Audit/blob/421a01dff3bc001271205942cf6a140dfdc8bdce/projects/APCI/APCILeanAudit/Interface.lean#L108-L112) preserves any collision under deterministic post-processing. [The new client](APCIClient.lean) applies both results.

For linear maps $R:X\to Y$ and $T:X\to Z$, the compatible sources after seeing $Rx$ are $x+\ker R$. Their possible answers are exactly

$$
Tx+T(\ker R).
$$

This gives three equivalent tests for exact recovery in finite dimensions.

1. Every two sources with the same receipt give the same answer.
2. $\ker R\subseteq\ker T$.
3. Stacking $T$ below $R$ adds zero rank.

Indeed the rank increase is $\dim T(\ker R)$ by rank-nullity on the restriction. Call that number $k$. If a linear supplement $S:X\to H$ works with $R$, even for a nonlinear decoder, $\ker R\cap\ker S\subseteq\ker T$. Rank-nullity on $\ker R$ gives $\dim H\ge k$. Conversely extend the linear map $T|_{\ker R}$ into its own image to all of $X$ by extending a basis. That gives a supplement of dimension precisely $k$. [Residual.lean](Residual.lean) proves the bound and attainment.

This optimum allows arbitrary linear observations. If the only allowed repairs are existing edges, the cheapest repair can require more edges. For example, from no readings, the coefficient $d$ is a single scalar. No individual edge gives it, since the unknown constant $a$ also contributes.

## Without choosing coordinates

Paper 7 uses an abelian category with an additive faithful length. The exact question there is whether $T$ factors through the coimage of $R$, canonically isomorphic to its image. We ask for a morphism on the reachable quotient. Existence of an extension to the entire output is a separate matter.

For every probe object $P$, compare arrows $x,y:P\to X$. If $Rx=Ry$ always forces $Tx=Ty$, take $P=\ker R$ and compare its inclusion with zero. This forces $T$ to kill the kernel. Conversely such a $T$ descends by the cokernel property. Two arrows with equal retained readings then agree after passage to the coimage because the map from the coimage into the output is monic. [Coimage.lean](Coimage.lean) proves these implications, including the whole-source criterion and persistence under post-processing.

For a retained family $A$ and a target family $B$, put $R=r_A$ and $T=r_B$. In this category the residual length still satisfies

$$
\ell(\operatorname{im}(T|_{\ker R}))
=\ell(\ker R)-\ell(\ker R\cap\ker T)
=\ell(\operatorname{im}r_{A\cup B})-\ell(\operatorname{im}r_A).
$$

The first equality is exactness for the restricted map. The second uses additivity twice and the common kernel of the stacked map. Repeated edges do not change the kernel. A zero length here gives an actual zero object by faithfulness.

**Why stop short of a price theorem here?** A general abelian category need not allow extension of a map on a subobject. In finite abelian groups take $R:\mathbb Z/4\to\mathbb Z/2$ to be reduction and $T$ the identity. The kernel has length one, yet every homomorphism to a simple group kills the order-two subgroup. A length-one homomorphic supplement cannot recover the input. A length-two one can. The vector-space attainment argument used splitting.

## What the estimate buys

Write $\mu=\mu_y$, $a=\sum_{e\in A}f_e$ and $b=\sum_{e\in B\setminus A}f_e$. Use [Lemma 5.2(2)](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2488-L2505) twice at the same source. If the absolute errors for $A$ and $A\cup B$ are bounded by $e$ and $f$, the residual length differs from

$$
\mu\big(\min(1,a+b)-\min(1,a)\big)=\mu\min((1-a)_+,b)
$$

by at most $e+f$. When the main term exceeds that budget we have a certificate of loss. When $a\ge1$ we get only an upper bound. A separate lower bound on the length of any nonzero residual, strictly greater than that upper bound, would promote it to exact recovery. The lemma does not supply such a uniform gap.

For the whole source use the vertex length from [part (1)](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2473-L2487). With uniform error constants, additivity and $\sum_y\mu_y=1$ give

$$
\sum_y \ell(\ker r_y)=\sum_y\mu_y(1-a_y)_++O(\epsilon_H)
$$

on a single source side. This implies the displayed erasure statement in the paper. It also gives the converse at the same error scale. [Deficit.lean](Deficit.lean) verifies the scalar error calculations including overlap and the granularity test.

## Arbitrarily small relative loss

Fix $n\ge1$ and a field with at least $2(n+1)$ distinct nonzero labels. The source is a polynomial $p$ of degree less than $n$ and one scalar $d$. Assign each edge a different label $t$ and let it read $p(t)+g_t d$. Make two sides, each with $n$ ordinary edges ($g_t=0$) and one special edge ($g_t=t^n$). Give each edge weight $1/(n+1)$.

Each whole side is invertible. The $n$ ordinary readings interpolate $p$ and the remaining one determines $d$. For **any** subset of $j$ edges, the low columns already have rank $\min(n,j)$ by interpolation. The augmented rank is at most $\min(n+1,j)$. Thus the normalized error relative to the clipped weight formula is at most $1/(n+1)$, simultaneously for every erasure.

Keep all $2n$ ordinary edges. Their weight is $2n/(n+1)$ and their normalized rank is $n/(n+1)$. All values of $d$ still fit. Any one special edge repairs this. [Panels.lean](Panels.lean) proves the all-subsets bound for arbitrary gains, the exact ordinary rank and the repair. The asymptotic interpretation uses the displayed family. This comparison does not model the paper’s arithmetic incidence restrictions or its full scale relations.

## The two mixed pairs

Set $n=3$ over the field with eleven elements, using labels 1 through 8. Four ordinary edges have rank three. One special edge and three ordinary edges have rank four. Suppose we keep two ordinary labels $i<j$ and both special edges. A difference polynomial vanishing at $i,j$ must be $c(t-i)(t-j)$. The other two conditions give the matrix on $(c,d)$

$$
\begin{pmatrix}
(4-i)(4-j)&4^3\\
(8-i)(8-j)&8^3
\end{pmatrix}.
$$

Its determinant vanishes exactly for $(1,3)$ and $(2,6)$ among the fifteen allowed pairs. [Exceptions.lean](Exceptions.lean) checks the modular calculation and the [two explicit witnesses](README.md#two-ways-to-lose-a-dimension). This accounts for all $15+2=17$ four-edge losses.

For the six ordinary readings, interpolation gives $p(4)=y_1-3y_2+3y_3$ and $p(8)=15y_1-35y_2+21y_3$. The cubic terms differ by the factor $8^3/4^3=8$, so $y_8=p(8)+8(y_4-p(4))$. [EightEdges.lean](EightEdges.lean) checks these recovery rules and the lower bound of eleven supplement states for edge 4. Edge 8 also has eleven values on the same fiber, since $8^3=6\bmod 11$ is invertible.

## Which cuts have to work?

The [printed proof of Lemma 5.2(2)](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L3298-L3317) gets its uniform lower bound from [Lemma 5.10](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2972-L2997). In original units the main kernel cost is $(H-b_y)_+\mu(P)$, with $b_y/H=a_y$. Its additional charge is the spectral energy plus $O(A_Y\mu(P))$. Dividing by $H$ and using [the cell estimate](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2701-L2741) with $A_Y\asymp d^{-1}$ gives the promised $O(\mu_y n/(dH))$. Here $n$ is the paper’s scale variable. Restricting a direct sum to the common domain costs at most the side cokernel. This last implication checks out conditional on those inputs.

The issue is joint detection. A single-edge computation cannot imply the rank for every subset. [The paper first fixes the graph](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2952-L2970), intersects the corresponding lattices and then [slices the source into layers](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L3131-L3197). With layer heights $h_i$, the excess is bounded by $\mu(P)D_y\sum h_i^2\le \mu(P)D_y\max h_i$. For each fixed graph $D_y$ is finite. [Lemma 5.11](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L3209-L3294) must control the other term independently of the partition before this limit. The underlying geometric construction remains an input.

We asked a more specific question. How much of this erasure statement does the **distribution conclusion** of [Lemma 8.3](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5111-L5217) use? The following calculation isolates one sufficient family of cuts. It does not replace the full arbitrary-subset assertion in Lemma 5.2 or the separate inequality (keep) in Lemma 8.3.

### A quantitative half-cut test

Fix the threshold, observations and activation order. At source $y$ let $m_y$ denote its cost increment. Each outgoing edge has weight $f_e>0$ and cost increment $m_e\ge0$. Pool the two sink sides as in the paper. Write

$$
s_y=\sum_e f_e,\quad R_y=s_y m_y,\quad M_y=\sum_e m_e,\quad
D_y=\sum_e|m_e-f_e m_y|.
$$

Here $D_y$ is the deviation, distinct from the local duration sum above. Sort on $m_e/f_e$ and let $L_y$ be the cost of the cheaper half **by weight**. Split a boundary edge proportionally for accounting. Drop its fractional part for the actual erasure. The cost of the retained whole edges is at most $L_y$.

Write $k_y\ge0$ for an allowance such that $m_y\le L_y+k_y$. The [marginal exchange argument](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5048-L5092) applied as in [the paper’s comparison](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5130-L5147) permits $k_y=(h/N)\ell(\ker r_y)$ for that whole-edge cut. The tensor factor integrates to $h$. This step uses the underlying commuting squares and exactness, without assuming proportional marginals.

Suppose $\sum_y M_y-2\sum_y m_y\le U$ and $\sum_y |R_y-2m_y|\le B$. We get the explicit inequality

$$
\boxed{\quad\sum_y D_y\le 3U+8\sum_y k_y+3B.\quad}
$$

**Proof.** Suppress $y$ and let $z$ be a weighted median of the ratios. The equal half weights cancel the median term. Thus $\Delta=\sum_e |m_e-zf_e|=M-2L$. Subtract and add the median in each summand of $D$. Since $|sz-M|\le\Delta$, we obtain $D\le2\Delta+|M-R|$. Empty lists give the same inequalities with zero sums.

Put $X=M-R$ and $P=(R/2-L)_+$. Then $0\le\Delta\le X+2P$, so $|X|\le X+4P$. Hence $D\le3X+8P$. Substituting $P\le k+(R-2m)_+/2$ gives

$$
D\le 3(M-2m)+8k+3|R-2m|.
$$

Sum over sources. [HalfCut.lean](HalfCut.lean) checks the median split, recentering and summation.

The whole-side comparison supplies $U$ and the mixing estimate controls $B$. For the whole-edge cut its weight is at least $s_y/2-\max_e f_e$. Thus its average deficit is small by mixing and the maximum-edge bound. To deduce small total deviation it suffices that the **sum** of the normalized kernel lengths for these cuts be small. The cuts are determined after seeing the marginal costs. This is a smaller proof obligation for that conclusion, not permission to verify just one preselected subset.

### Why 3 and 8 appear

The two coefficients are individually sharp for the scalar assumptions when $s_y=2$. This is a reviewer control. We claim no realization of these extremizers by arithmetic graphs.

Take $0<t<1$, $a=t/(1+t)$ and $m=1$. Give three pieces weights $a,1-a,1$ and respective ratios $0,1+t,1+t$. The cheaper half costs one, so $k=0$, $M-2=t$, and $D/t=(3+t)/(1+t)\to3$. Next add a second source with $m=1$, total weight two and every ratio $1-t/2$. Its $M-2=-t$, $D=t$ and $k=t/2$. The total excess now vanishes. Total deviation divided by total allowance is $(8+4t)/(1+t)\to8$. No assumption here identifies an arbitrary tiny positive kernel with zero.

**Disposition.** The estimate needed for the later cost comparison survives without exact decoding. What remains open in this review is whether the same arithmetic system supplies all the required maps, contact formulas, layer estimates and energy comparisons with uniform constants. The finite examples challenge an inference to exact recovery, which the paper does not require.
