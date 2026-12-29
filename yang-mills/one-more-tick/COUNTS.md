# An alternative instrument made of labelled counts

[Overview](README.md) · [Positive expansion](ShiftedKernel.lean) · [Continuous-state estimate](FiniteReader.lean) · [Count bounds](CountReadout.lean)

This is a second construction, motivated by the need to obtain a signal from neighboring slices. It is separate from the gauge-projected polynomial row theorem and its continuum client. It uses an ideal joint measurement of an ordered pair, and can be very large.

## The recipe

For the fundamental SU(2) representation write each spatial link as a unit quaternion. A slice of $M$ links has $4M$ real coordinates $x_i\in[-1,1]$. In a common temporal-gauge frame the time-link score is $x\cdot y$. Define two nonnegative features per coordinate,

$$
v_{i,\pm}(x)=\sqrt{\beta/2}\,(1\pm x_i).
$$

Given neighboring slices $x,y$, draw independent Poisson counts with rates $v_{i,\pm}(x)v_{i,\pm}(y)$. Keep the coordinate and sign on each count. The sum of rates is $z=\beta(4M+x\cdot y)$, between $3\beta M$ and $5\beta M$. This sampler uses neither the vacuum nor a fitted mass. Choose an integer $L$ and report a single flagged overflow if the total is at least $L$. The remaining count vectors form a finite alphabet. Do not silently replace an overflow with evidence of zero counts.

## Why it measures slow states

The stationary neighboring pair has a symmetric density $e^{z(x,y)}$ relative to $\alpha(dx)\alpha(dy)$ for a finite measure $\alpha$. The factors that depend on just one endpoint, the ground state and the constant shift are included in $\alpha$. Multiplying by the Poisson probability cancels the exponential. For count vector $c$ the resulting joint law is

$$
\frac{\prod_j v_j(x)^{c_j}\prod_j v_j(y)^{c_j}}{\prod_j c_j!}
\,\alpha(dx)\alpha(dy).
$$

Conditional on the exact counts of positive probability, the two endpoints are independent with the same conditional law. For centered real $f$ the squared prediction norm from the complete counts is exactly $\mathbb E[f(X)f(Y)]=\langle f,Kf\rangle$ in stationary units. For the capped instrument one may abstain on overflow. The partial predictor retaining only nonoverflow outcomes has squared norm

$$
\mathrm{Score}_L(f)=\sum_{n<L}\frac1{n!}
\sum_{j_1,\ldots,j_n}
\left(\int f(x)\prod_{k=1}^n v_{j_k}(x)\,d\alpha(x)\right)^2.
$$

The ordered sum groups into count multiplicities by the multinomial formula. The full conditional expectation on the coarsened alphabet, including the overflow label, does at least as well in squared norm. The partial predictor itself need not be centered when the overflow bin is assigned zero.

For $e^{5\beta M}\le 2^L\delta$, the checked integral bound gives

$$
\langle f,Kf\rangle-\delta\|f\|^2
\ \le\ \mathrm{Score}_L(f)\ \le\ \langle f,Kf\rangle .
$$

Thus a unit state with lag-one value at least $e^{-aE}$ has at least $e^{-aE}-\delta$ in these squared scores. The proof uses the pointwise relative Taylor bound against $(f(x)^2+f(y)^2)/2$ and monotonicity of the sums of squares. It applies on a compact state space with a finite base measure, continuous coordinates and continuous inputs. Passing to square-integrable inputs under the stationary law follows by density and bounded conditional expectation. The identification of the stationary measure, sampler, grouping, and density passage are hand arguments.

A physical reading requires a common frame across the pair. An optional procedure is to apply one common random residual gauge transformation to both endpoints before generating counts. The joint law with gauge-invariant endpoint observables is unchanged by that randomization. Independently transforming each endpoint without a connecting transporter is a different experiment. These are auxiliary labels. There is no claim that an individual count is gauge invariant or directly measurable as a continuum field.

## Where the shift comes from

The source's signed row space uses $M$ inside its shift. We use $4M$ for a symmetric finite decomposition into **nonnegative** features of the linear intensity. The price is necessary within that class. Repeat a single unit quaternion $x$ on every link. Then such a representation restricts to

$$
 F(x)\cdot F(y)=C+s\,x\cdot y,\qquad s=\beta M,\qquad F_j(x)\ge0 .
$$

No affineness assumption is needed. Half the sum of the feature vectors at an antipodal coordinate pair gives a common vector $A$ and half their differences give $B_i$. By taking inner products with all $F(y)$ one obtains $F(x)=A+\sum x_i B_i$ on the sphere. In each coordinate $j$ the linear part must have norm at most $A_j$, by evaluating opposite its slope. Summing gives $C=\|A\|^2\ge\sum_i\|B_i\|^2=4s$. Our features attain the bound. [ShiftPrice.lean](ShiftPrice.lean) proves the lower bound in arbitrary finite dimension and specializes it to four.

This is not a lower bound on all samplers, the number of physical observables or the optimal spatial resolution.

## An exact small failure control

For a one-sign toy chain with pair weight proportional to $e^{\beta xy}$, take $r=e^{2\beta}>1$. At equal signs the matching count has mean $2\beta$. At opposite signs it is zero. Keeping only whether a count occurred **and its sign** gives prediction norm squared $(r-1)/(r+1)$ for the unit sign. Erasing the sign gives zero. The total count is insensitive to simultaneous flipping. [checks.py](checks.py) verifies five exact rational instances, after grouping the counts into zero and positive. This is a test of the measurement logic and does not estimate a Wilson gap.

