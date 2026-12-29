# What the second tick buys

[Try the example](https://grativy6.github.io/peer-review/yang-mills/one-more-tick/explore.html) · [One-reading theorem](BRIDGE.md) · [Lean block proof](TwoTick.lean)

## One identical reading, two answers

Take one visible mode and one hidden mode. Compare

$$
S_A=\begin{pmatrix}37/50&0\\0&1/8\end{pmatrix},
\qquad
S_B=\begin{pmatrix}37/50&1/10\\1/10&3/40\end{pmatrix}.
$$

Both return $37/50$ at the first tick. Both have discarded-column norm exactly $1/8$. Both are positive contractions. Yet only A is at most $3/4$ in every direction. For B the determinant of $(3/4)I-S_B$ is negative. At tick two the visible returns differ by exactly $1/100$. These implications are checked in [Bench](Bench.lean).

For a four-state realization use independent uniform signs $x,y$. With $b,c,d$ the visible, cross and hidden entries respectively, use the transition probability

$$
\frac{1+bxx'+c(xy'+yx')+dyy'+xyx'y'/40}{4}.
$$

The constant has return 1, the two signs have the displayed block and $xy$ has return $1/40$. The extra centered mode is discarded, with smaller norm than $1/8$. Symmetry gives detailed balance. [checks.py](checks.py) verifies strict positivity, stochasticity, the actions and the verdicts at every displayed slider value. This synthetic example is not a Wilson realization.

## A test that keeps the direction of leakage

On the centered space split a positive transfer as

$$
 S=\begin{pmatrix}B&C^*\\ C&D\end{pmatrix}.
$$

The two measured compressions are $M_1=B$ and $M_2=B^2+C^*C$. Thus $H=M_2-M_1^2=C^*C$ records the size **and retained direction** of the excursions. Assume $\|S Q\|\le\epsilon<\tau<1$. The entire hidden column must obey $D^2+CC^*\le\epsilon^2 I$. In particular $D$ is bounded above by

$$
R=(\epsilon^2 I-CC^*)^{1/2}
$$

by operator monotonicity of the square root. This is the largest admissible positive hidden block under the column constraint. It satisfies equality in the constraint, and $R\le\epsilon I$. The comparison uses only the one fixed decomposition.

Complete the square in the hidden variable. The worst-case test for all such hidden blocks is

$$
B+C^*(\tau I-R)^{-1} C\le \tau I.
$$

Indeed the maximal quadratic expression in $y$ for fixed $x$ occurs at $y=(\tau I-R)^{-1}Cx$. The operator inverted here is strictly positive. [TwoTick.lean](TwoTick.lean) checks the column comparison given its budget form, the largest positive completion via Mathlib's monotone square root, and both directions of the worst-case test given an upper ceiling and the response equation.

To compute in the finite retained space only, diagonalize $H$. For an eigenvector $x$ with eigenvalue $h>0$, $Cx$ is an eigenvector of $CC^*$ with eigenvalue $h$. For $h=0$ it vanishes. Therefore the correction is a function of the measured matrix $H$ alone,

$$
B+f(H)\le \tau I,\qquad f(h)=\frac{h}{\tau-\sqrt{\epsilon^2-h}}.
$$

There is no need to assume $B$ and $H$ commute. This reduction to a retained eigenbasis is a hand deduction. For one visible and one hidden coordinate the test reduces to the scalar determinant check when the hidden column saturates its bound.

If the two readings are realizable by at least one positive contraction, the largest completion preserves positivity of the whole matrix, since it only increases the hidden diagonal block. It may exceed norm one. If it violates the target, either the original realization already violates it or an interpolated hidden block has norm strictly between $\tau$ and one. Convexity preserves the column bound, positivity and the first two readings throughout. This proves sharpness of the robust test among abstract positive contractions with realizable data, with no promise that the intermediate completions arise from Wilson dynamics.

## Boundary

Recovering $H$ requires true two-time observations. Squaring the compressed one-step matrix inserts a projection in the middle and always removes $H$. With measured noise, certify a bound on $H$ and its admissible range before applying an exact matrix formula. The sources for the earlier direction-sensitive insight and the underlying matrix tools are in [SOURCES](SOURCES.md).

