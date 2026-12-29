# Which combination moves?

[Overview](README.md) · [Experiment](https://grativy6.github.io/peer-review/yang-mills/the-second-voice/explore.html) · [Whole-family proof](PROOF.md)

## 1. Exact decision at one lattice site

Let $A$ be the linear map taking the difference between the two adjacent path insertions. Its squared norm on a vector is the one-tick movement $J$. For a proposed coefficient $d$ and mesh $a$ set $t=d a$. Define

$$
p(x)=t\|x\|^2-\|Ax\|^2,\qquad
h(x,y)=t\langle x,y\rangle-\langle Ax,Ay\rangle.
$$

The first argument of the inner product is conjugate-linear. A nonzero $x$ wins when $p(x)\le0$. If neither member wins individually, compute

$$
D=p(x)p(y)-|h(x,y)|^2,\qquad
w=p(x)y-h(x,y)x.
$$

Some combination wins **if and only if** $p(x)>0$, $w\ne0$ and $D\le0$. Indeed $h(x,w)=0$ and $p(w)=p(x)D$. The orthogonality for this form makes the two costs add in the new coordinates. Every original combination, multiplied by $p(x)$, has such coordinates. A zero first input reduces to the other input. The guard $w\ne0$ handles the dangerous equality case of proportional signals. [Pencil](Pencil.lean) · [Complete decision](WhichVoice.lean#L34) · [Wilson specialization](PairTest.lean)

This gives an exact target test with no division by a small norm. Physical or numerical estimates still have to certify each sign.

## 2. Area from four readings

The complex Gram area of two signals is

$$
G(x,y)=\sqrt{\|x\|^2\|y\|^2-|\langle x,y\rangle|^2}.
$$

Write $X,Y,S,Q$ for the squared norms of $x,y,x+y,x+\mathrm i y$. Then

$$
4G(x,y)^2=4XY-(S-X-Y)^2-(Q-X-Y)^2.
$$

[FourReadings](FourReadings.lean) verifies the identity, including the complex sign convention. Measure once before and once after the same block $P$. Each mixed reading must come from the same two vectors with the same relative phase.

If $G(x,y)>0$ and $G(Px,Py)\le cG(x,y)$, $c>0$, some nonzero vector $v$ in the span satisfies $\|Pv\|^2\le c\|v\|^2$. First try $x$. If that fails, take

$$
v=\|Px\|^2 y-\langle Px,Py\rangle x.
$$

Its output is perpendicular to $Px$ and $\|Pv\|^2=\|Px\|^2G(Px,Py)^2$. Its input satisfies $\|x\|^2\|v\|^2\ge\|Px\|^4G(x,y)^2>0$. The result follows by cancellation. A pair with zero area is ineligible for this ratio. The direct decision in Section 1 still works. [Area](Area.lean) · [Bridge](AreaTest.lean)

At one site this is a sufficient test. It may be conservative. With $k=\lceil1/a\rceil$, the Wilson return differences decrease, giving

$$
\|v\|^2-\|Pv\|^2\le kJ(v),\qquad
\frac{J(v)}{a\|v\|^2}\ge\frac{1-c}{1+a}.
$$

The first inequality sums $2k$ consecutive differences using $J(v)=2(C_v(0)-C_v(1))$. [OneBlock](OneBlock.lean#L43) checks the lattice bound. [The stronger common conclusion](PROOF.md) uses separated rounds and fixed-time limits.

## 3. A missing observation that really matters

Use one positive diagonal transfer $T=\operatorname{diag}(7,1,7,1)/8$ on four complex coordinates. Let

$$
x=(1,1,0,0),\qquad y=(\mathrm i,-\mathrm i,0,0),\qquad z=(0,0,1,1).
$$

The two pairs are $(x,y)$ and $(x,z)$. For real $a,b$, the two mixtures $ax+by$ and $ax+bz$ have identical diagonal returns at **every** integer power of $T$. Each speed receives input weight $a^2+b^2$. For $x+\mathrm i y$ the slow part cancels exactly. Its squared retention over one block is $1/64$. Every nonzero complex combination of $x,z$ retains $25/64$.

| Reading | Start, both pairs | Later, pair A | Later, pair B |
|---|---:|---:|---:|
| First squared norm | 2 | 25/32 | 25/32 |
| Second squared norm | 2 | 25/32 | 25/32 |
| Squared norm of sum | 4 | 25/16 | 25/16 |
| Squared norm after quarter-turn | 4 | 1/16 | 25/16 |
| Area | 2 | 7/32 | 25/32 |
| Fraction of area retained | 1 | 7/64 | 25/64 |

[Lean control](BlindChannel.lean) checks the transfer powers, all real coefficients and the opposite answers at threshold $1/4$. The dial varies the phase and also explores other fast factors. These examples are finite spectral models. They do not assert that a particular pair occurs in the physical contest.

## 4. Why adjacent pairs alone are a trap

For a separate scalar control put slow amplitudes $s_j=1-1/(j+2)$ in orthogonal blocks, each with a fast amplitude $1/4$. Inside block $j$ use the two sum and difference directions. Their area fraction is $s_j/4<1/4$ forever. Across distant blocks the fast direction of one block cannot cancel the slow coordinate of the other. The slow spectral edge still tends to one. This illustrates why a succession of disjoint favorable pairs cannot by itself implement the nested quantifiers. It is an illustration on an ordered list of vectors, without a claim about endogenous Wilson winners.
