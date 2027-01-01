# How long can two skies agree?

[The Missing Tide](README.md) · [Play the two skies](https://grativy6.github.io/peer-review/openai/the-missing-tide/explore.html#skies) · [Planar repair](REPAIR.md) · [What the actual encounter can read](ENCOUNTER.md)

Here are two different prices for recovering what the original readings lost. One counts real numbers. The other asks how far down a series we have to look when an instrument discards everything constant in a turn.

Throughout, the original highest frequencies have already given the observer $p$ distinct nonzero projected nodes $b_i$ and positive weights $w_i$. As in [Paper III, §2](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L380-L432), the individual masses are unknown. Our extra readings are observations of the **static Newton kernel**. No time derivatives or changes in the sky are needed.

## One extra number per star

Imagine two sites on the same projected ray, with nodes 1 and 2 and unit weights. Give them distances $1/3$ and $1/4$. Now exchange those distances. For each site choose its mass equal to its distance and set its height as in [the inversion formula](REPAIR.md). Both skies are feasible.

| Reading | First sky | Second sky |
|---|---:|---:|
| Unordered mass list | $1/3,1/4$ | $1/3,1/4$ |
| All highest moments | $1+2^m$ | $1+2^m$ |
| Total quadratic mean | $-35/4$ | $-35/4$ |
| Sum of weighted inverse squared distances | 25 | 25 |
| Same sum with each contribution multiplied by its node | 41 | 34 |

Subtract 25 from the last row. That gives the inverse squared distance of the **second** star. The ordinary total and one sum weighted by the site numbers suffice to assign both distances. This example is about planar coefficients. No physical tilt is needed for it.

**Sharp cost.** Given the high readings, exactly $p$ additional real linear readings of the calibrated second band suffice in the worst case for all distances, even allowing the next linear question to depend on previous answers. Here a complex answer costs two real readings if both components are kept.

**Proof.** Write $y_i=w_i/|X_i|^2$. The feasible set contains the entire open region $y_i>w_i|b_i|^2$. Its coordinates vary independently. After the known part is removed, the complex observation at index $m$ is $\sum b_i^m y_i$. The real and imaginary rows for $0\le m<p$ together have real rank $p$, since a vector killed by all of them is killed by the invertible complex Vandermonde matrix. Pick $p$ independent real rows using only the known nodes. This is the upper bound.

For the converse, run a deterministic reader at an interior point. If it stops after fewer than $p$ scalar linear questions, the rows it chose have a common nonzero null vector. Move the point a sufficiently small distance along that vector. All coordinates remain feasible. The first answer stays the same, so the reader asks the same second question, and so on through the stopping decision. Its entire transcript is identical although at least one distance changed. This lower bound presumes exact real linear queries of $y$ after calibration. It does not bound arbitrary encodings.

**Change the question.** To read just one linear quantity, it suffices that its row belong to the span of the measured rows. Otherwise there is a silent displacement that changes the answer. The elementary feasibility check in [Tilt.lean](Tilt.lean) and [Tilt.v](Tilt.v) shows that every displacement occurs between two physical parameter vectors in the open region. The dimension count and adaptive argument above are on paper.

## When the instrument forgets the average

Now allow the probe to travel on a circle **above** the horizontal plane. It sees the changing part of each Taylor coefficient, losing the part that stays constant around a turn. Can we still learn the distances? We can even tell which side of the plane each star occupies.

**Sharp degree.** For $p$ known nodes and weights, nonconstant angular coefficients of the static potential through degree $p+1$ on a single calibrated tilted direction suffice to recover the signed heights. Degree $p$ can fail even to determine the **total planar quadratic mean**. Degree here counts powers of the spatial expansion parameter, not frequency or elapsed time. The highest-frequency data used to identify the nodes may already extend to degree $2p+1$. The threshold concerns the *additional* readings only.

### Why degree p + 1 works

Let $h_i=X_{i3}/|X_i|^2$ be the signed inverted height. For a fixed direction $Q$ write $q=Q_1+iQ_2$, $Z=Q_3$. Both must be nonzero. Rotate this direction about the vertical axis by yaw $\theta$, so its horizontal coordinate becomes $qz$ with $z=e^{i\theta}$. At scale $s$ the kernel is

$$
\sum_i w_i\left(1-s(b_i qz+\bar b_i\bar q z^{-1}+2h_iZ)
+s^2(|b_i|^2+h_i^2)|Q|^2\right)^{-1/2}.
$$

This is the [Newton expansion used in Paper III](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L7140-L7159) with its initial exterior scale factor removed.

At degree $m+1$ and frequency $m\ge1$, exactly one selection is vertical and all the others turn forward. A backwards selection or a quadratic term would lose at least two frequencies. Thus

$$
[s^{m+1}z^m]V=2(m+1)c_{m+1} Z q^m
\sum_i w_i b_i^m h_i,\qquad c_n=4^{-n}\binom{2n}{n}.
$$

Divide by the known nonzero factor. For $m=1,\ldots,p$ these are the first $p$ moments of $w_i b_i h_i$ starting at power zero. [Tilt.signed](Tilt.lean) applies the same elimination as [Nodes.recover](Nodes.lean). Divide by $w_i b_i$ to recover each $h_i$, then use $d_i=|b_i|^2+h_i^2$ for the distances and $X_{i3}=h_i/d_i$ for the signed physical heights. If $Z=0$ the signal vanishes. A small tilt can also make this exact inversion sensitive to noise.

### Why degree p sometimes fails

For three stars use real nodes $1,2,3$ and weights $3,3,1$. Give one sky heights $(0,1,0)$ and the other $(1,0,1)$. These are inverted heights. The moving terms cancel through degree three because

$$
-3+3\cdot2-3=0,\qquad -3+3\cdot 2^2-3^2=0.
$$

At the next power the difference is $-3+3\cdot2^3-3^3=-6$. Meanwhile the weighted sums of squared heights differ by $-1$, so the planar means already differ by $1/2$.

For arbitrary $p\ge1$ choose $b_i=i$, $w_i=\binom pi$, $1\le i\le p$. In the first sky set $h_i=H>0$ for even $i$ and zero for odd $i$. In the second, reverse those choices. Every site corresponds to a positive mass at a finite position. The two lists agree in all highest moments to every degree.

At spatial degree $n$, each monomial is a direction-dependent coefficient times $b_i^j h_i^{n-j}$. This follows by ordinary expansion, since the nodes are real. A nonconstant yaw term needs $j\ge1$. Terms with $j=n$ agree between skies. For $1\le j<n\le p$, all other differences are multiples of

$$
H^{n-j}\sum_{i=1}^p(-1)^i\binom pi i^j=0 .
$$

The cancellation is the $p$th finite difference of a polynomial of degree less than $p$. The missing index zero contributes nothing at positive powers. At power zero it would have contributed one, so the signed sum on the positive nodes is $-1$. Hence the planar means differ by $H^2/2$. The first separating tilted coefficient above has $m=p$, where the signed power sum is $(-1)^p p!$. The obstruction works simultaneously for **every** test direction up to degree $p$.

For $p=3$ this explains why the [two-site reader](ENCOUNTER.md) cannot automatically be generalized. Even every moving coefficient through cubic degree can miss the answer. A gate that sees a constant component, higher orders, or extra motion has different evidence. The threshold here is for the static kernel, with no claim about the full encounter’s optimal cost.

The signed Pascal recurrence, the vanishing intermediate moments, the nonzero first separating moment and the retained constant are proved in [Finite.lean](Finite.lean) and [Finite.v](Finite.v). The identification of those polynomials with the Newton coefficients is a hand proof.

[Exact independent checks](tilt_check.py) · [Replay](CHECKS.md)
