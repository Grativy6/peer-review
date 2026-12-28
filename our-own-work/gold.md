# The residual remembers the index

[Review 18](README.md) · [Play GOLD](https://grativy6.github.io/peer-review/our-own-work/gold.html) · [GOLD v0.1](https://doi.org/10.5281/zenodo.22236848) · [Lean proof](proofs/GoldenResidual.lean) · [How to replay](VERIFY.md)

**Corrected in [GOLD v0.1.1](https://doi.org/10.5281/zenodo.25728820), §6.1, p. 15 and the table on p. 21.** Theorem 3 stands. The new corollary explains when the residual alone identifies the step.

In v0.1 the sentence immediately after Theorem 3, §6.1, p. 15, reads “The pair reconstructs phase, not the integer index n.” Under an exact reading the index is unique. The displayed phase formula itself gives no numerical procedure for recovering it from a noisy measurement.

## A three-line proof

Let $\beta=\varphi^{-2}=(3-\sqrt5)/2$, $K_n=\lfloor6n\beta+1/2\rfloor$, $j_n=K_n\bmod 6$, and $\varepsilon_n=2\pi n\beta-(\pi/3)K_n$. If two exact residuals agree, then

$$
6(n-m)\beta=K_n-K_m\in\mathbb Z.
$$

Unequal indices would make $\beta$ rational. Therefore $n=m$. **The residual alone suffices.** The proof uses only the integrality of the subtracted codes and irrationality of the slope. It needs neither the sector nor nearest-integer rounding.

The converse does use the specified rounding. If $\beta=a/d$ with $d>0$, then $K_{n+d}=K_n+6a$. Both $j$ and $\varepsilon$ repeat after $d$ steps. Thus for this code, index identifiability on the positive integers is equivalent to irrationality. Lean 4.32.1 checked both directions, the golden specialization, an exact left inverse, and impossibility with a fixed finite alphabet over all positive indices.

There is also a direct recovery formula when the residual is supplied in exact algebraic coordinates. Write $3\varepsilon_n/\pi=u+v\sqrt5$ with rational $u,v$. Then $u=9n-K_n$ and $v=-3n$. Read off $n=-v/3$. This representation assumption matters. A rounded angular measurement does not supply those coefficients.

## How far can a rounded instrument go?

Fix the scale before seeing the answer. Put $D_n=3\varepsilon_n/\pi$ and report $\lfloor M D_n+1/2\rfloor$, optionally alongside $j_n$. The following are the first repeated outputs in increasing order from $n=1$. Each cell names the earlier and later index.

| $M$ | Rounded residual alone | Sector and rounded residual |
|---:|---:|---:|
| 10 | 1 and 8 | 7 and 41 |
| 100 | 1 and 25 | 3 and 380 |
| 1,000 | 2 and 331 | **3 and 4,184** |
| 10,000 | 1 and 7,729 | 13 and 28,670 |

At $M=1000$, indices 3 and 4,184 both display sector 1 and code −125. Through 4,183 the pair is unique in this particular experiment. The result uses integer comparisons throughout. To round $3n\sqrt5$ to $a$, test $(2a-1)^2<180n^2<(2a+1)^2$. Then $K_n=9n-a$. Apply the same test at $Mn$ to obtain the quantized code without computing a floating-point angle. [Program and bounds](checks/invariants.py).

For a different question, suppose a reader has an error bound and knows $1\le n\le N$. For unequal indices set $h=n-m$ and $u=9h-(K_n-K_m)$. Then $D_n-D_m=u-3h\sqrt5$ has absolute value below 1. Its product with its conjugate is the nonzero integer $u^2-45h^2$. The conjugate has magnitude below $1+6\sqrt5|h|$. Hence a sufficient absolute error margin on $D$ for unique nearest recovery is

$$
\delta<\frac{1}{2(1+6\sqrt5(N-1))}.
$$

This conservative bound is a paper derivation. The finite table is a separate exact computation. Neither relies on an infinite-precision instrument.

## Suggested replacement

> The displayed formula reconstructs the phase modulo one turn. Since the slope is known and irrational, the exact residual also determines the index uniquely on the orbit. Keeping only the sector loses this information. A fixed finite readout cannot distinguish every positive index.

Correct the mismatched absolute-value delimiters in the theorem and proof on PDF page 15 as a separate typesetting fix. PAL v2.4-T ¶1412 asks for phase reconstruction and sector loss. Both survive. Add an exact-residual collision challenge and a rounded collision control to that test.

## Unresolved

The intended engineering tolerance and maximum index are design choices. None is needed to settle the exact identifiability question.
