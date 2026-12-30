# One Floor for Every Round

**Review 21 · [Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 30 December 2026 · AI-assisted mathematics and Lean formalization**

[Proof map](MAP.md) · [Verification](VERIFY.md) · [Replay output](replay.txt) · [Download the study](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/one-floor-for-every-round.zip) · [Previous study](https://github.com/Grativy6/peer-review/tree/5fce4b24c27c1005ab3c3995942e18cef0933773/yang-mills/when-the-switch-hardly-ever-matters)

Fix an even Wilson lattice. Choose one positive number before anyone supplies the competitors or names two rounds. Can we guarantee that much response, relative to the surviving signal, for every pair that spans a plane?

**Yes, at that fixed lattice.** The [winner theorem](Winners.lean#L38) gives the common coefficient. Its [ceiling](Refinement.lean#L66) goes to zero as the lattice grows or gets finer. A uniform physical lower estimate through both limits remains open.

## What changed

The old [finite positivity argument](https://github.com/Grativy6/peer-review/blob/5fce4b24c27c1005ab3c3995942e18cef0933773/yang-mills/all-at-once/StrictLoss.lean#L36) chose a positive number after seeing the round pair. Here the number can be fixed before anyone supplies the list of competitors.

| Quantity | May depend on |
| --- | --- |
| Positive lower coefficient | Wilson family and lattice site |
| Two prepared winners | Competitor list, rounds and site |
| Centered mixture and active link | The realized pair |
| Rotation maximizing the reference displacement | The endpoint profile and link |

The starting vectors must span a genuine plane. With zero starting area the argument selecting an independent centered direction would fail. No hypothesis of slow survival, continuum matching, boost symmetry or a continuum spectral gap is used in the finite theorem.

## Statement

Let $i=(\ell,V)$, $a=A/2^\ell$, $L=(V+2)2^\ell$ and $N=3L^3$. Assume $L$ even. The spatial configuration group is one copy of SU(2) per link. Write $\nu$ for product Haar probability and $w=\Omega^2$ for the positive continuous vacuum density, with $0<m\le w\le M$. Bounds exist by compactness. Let $n\ge1$ be the finite multiplier from [Walk](Walk.lean) for the permitted identity neighborhood in SU(2). Its defining property is that a subadditive displacement, zero at the identity and at most $b$ on permitted turns, is at most $nb$ on the entire group. This is an existence result. We have not evaluated the best multiplier numerically.

For any two winners $x,y$ of positive starting Gram area, let $P$ be one physical block. There is a nonzero $v=\Omega F$ in the span of $Px,Py$, orthogonal to the vacuum, and a legal full plan with

$$
\boxed{\displaystyle
J \ \ge\ \frac{1}{2N n^2}\left(\frac{m}{M}\right)^2\|v\|^2.}
$$

$J$ is the price-weighted second moment in [Comparison.lean](https://github.com/Grativy6/peer-review/blob/5fce4b24c27c1005ab3c3995942e18cef0933773/yang-mills/when-the-switch-hardly-ever-matters/Comparison.lean). The plan uses one active link. The same bound holds for every represented centered vector, with an individually chosen plan. [Uniform](Uniform.lean) · [Actual winners](Winners.lean)

## Why it works

1. **Take out the vacuum.** Two independent starting vectors contain a nonzero centered combination. If the first is centered use it. Otherwise use $\langle\Omega,x\rangle y-\langle\Omega,y\rangle x$. Its area with $x$ proves it is nonzero. Vacuum stationarity, symmetry and heat injectivity preserve centering and nonvanishing. Heat gives the continuous endpoint profile. [CenterPlane](CenterPlane.lean)
2. **Move the whole field.** Set $D(h)^2=\int |F(x)-F(hx)|^2\,d\nu(x)$. Every constant $c$ satisfies $M\int|F-c|^2\,d\nu\ge\|v\|^2$ by orthogonality. Average over translations and interchange the integrals. Some $h$ must satisfy $D(h)^2\ge\|v\|^2/M$. [Displacement](Displacement.lean)
3. **Pay by squares.** Write $b_j$ for the greatest $D^2$ attainable by an allowed turn of link $j$. The allowable set is compact. The word bound extends this to $n^2 b_j$ for an unrestricted turn. The four-point argument below proves $D(h)^2\le2n^2\sum_j b_j$. A triangle inequality on lengths followed by squaring would cost an additional factor of order $N$. [Square](Square.lean) · [Cover](Cover.lean)
4. **Read one link.** Some $b_j$ is at least $\|v\|^2/(2Mn^2 N)$. Turn that link and set all other rotations to the identity. The averaging orbit is trivial. The numerator includes $w^2\ge m^2$ and the normalized cost density $(w+\mathrm e\,w\circ h^{-1})/(1+\mathrm e)$ is at most $M$. This gives $J\ge(m^2/M)b_j$. [Isolate](Isolate.lean) · [Single](Single.lean) · [Maximum](Maximum.lean)

### The four-point step

Suppose $S$ has already moved other coordinates and $T$ turns a fresh link. Pick a turn $H$ of that link maximizing $D(SH)^2$ over all its rotations. The Hilbert-space four-point inequality and translation invariance give

$$
D(ST)^2+D(SH)^2
\le D(S)^2+D(STH)^2+D(T)^2+D(H)^2 .
$$

The two fresh-link turns need not commute with each other. Both commute with $S$, and $TH$ is another turn of that same link. Maximality cancels the troublesome term. Thus appending this link adds at most $2n^2 b_j$ to squared displacement. Induct over the links. The maximizing turn here is only a comparison tool. The measurement itself respects the small-turn budget.

## Where the factor of N goes

If we evaluate each chosen turn **in isolation** and add up the resulting readings, the same argument gives

$$
J_{\rm apart}\ge\frac{1}{2n^2}\left(\frac{m}{M}\right)^2\|v\|^2.
$$

There is no explicit link count in this estimate. Counting the isolated bills against a single prediction error requires a compatibility check. For a fixed simultaneous plan let $A_j$ average the forbidden turns. For one real component write $g=w(F-F\circ h)$ and $q=(w+\mathrm e\,w\circ h^{-1})/(1+\mathrm e)$. Then

$$
J_{\rm apart}-J_{\rm together}
=\sum_{j,c}\int q\left(\frac{g}{q}-\frac{A_jg}{A_jq}\right)^2d\nu.
$$

This is the exact missing charge. Lean uses the unnormalized price inside the integral and multiplies outside by $(1+\mathrm e)^2$, which gives this expression. The sum ranges over links and real and imaginary components. The identity works with either permission rule. [Loss](Loss.lean) · [Ledger](Ledger.lean)

### A four-switch check

For independent fair signs use $F=x_1x_2+x_3x_4$ and $G=x_1x_3+x_2x_4$. Both have variance two and give the identical isolated readings $(4,4,4,4)$. Each reader sees its own switch. In plan A, reader 2 also sees 1 and reader 4 also sees 3. In plan B, reader 3 also sees 1 and reader 4 also sees 2.

| Simultaneous reading | Plan A | Plan B |
| --- | ---: | ---: |
| $F$ | 8 | 0 |
| $G$ | 0 | 8 |

So the four individual strengths alone do not tell you which plan to use. With the parity of all $N$ signs, every isolated reading is 4, while at most one reader may see all other switches under the one-direction rule. Grant the last reader that access to attain 4. Thus the fraction $1/N$ of the isolated bill can be sharp in this model. This does not establish sharpness for a Wilson winner. The [finite control](control.py) checks 729 permission patterns for three signals under two laws.

## Unresolved

The rate requested in the physical test divides the displayed coefficient by the mesh. Our particular certificate satisfies

$$
0<d_i=\frac{(m/M)^2}{2Nn^2 a}
\le\frac{1}{6A(V+2)^3\,4^\ell}.
$$

[Refinement](Refinement.lean) proves this ceiling, convergence to zero as volume grows at any fixed depth, and convergence in the original nested resolution filter. This puts **no upper bound on the best pooled score**. It rules out extracting a common rate just by optimizing the density bounds or the word multiplier in this one-link calculation.

The remaining problem is to find a plan on sufficiently many selected pairs and sites for which the isolated total minus its actual loss stays above one fixed multiple of $a\|v\|^2$. Global density contrast can also degenerate. A bound that only removes the explicit link count is insufficient.
