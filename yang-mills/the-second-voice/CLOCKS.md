# Three clocks and a forbidden phase

[Overview](README.md) · [Try the clocks](https://grativy6.github.io/peer-review/yang-mills/the-second-voice/explore.html) · [Where this enters](PROOF.md)

## What we have to exclude

A normalizable positive-energy eigenvector $y$ would obey $U(t,0)y=e^{imt}y$ with $m>0$. A continuous spectrum can still begin at $m$. The proof concerns an actual Hilbert-space vector. It leaves generalized momentum eigenstates and particle mass shells untouched.

We use the spacetime translations on the same Hilbert space, their addition law, the identification of their time subgroup with the authors' real-time flow, and the authors' `YM.Joint.Boosts` conjugacies. See [Shabir, Gunara and Faizal, p. 528](https://arxiv.org/pdf/2612.30552v1#page=528) and the [verification notes](VERIFY.md). We make no choice of a continuous family of boost implementers.

## 1. The sign of the generator

The Euclidean time convention is $S(t)y=e^{-mt}y$. Differentiate the right difference quotient $(y-S(t)y)/t$ at zero. The full graph law gives $(y,my)\in D.\mathrm{graph}$. In the release's real-time convention the derivative on the domain is $+\mathrm iD$. Differentiate $e^{-\mathrm i mt}U(t,0)y$. Its derivative is zero and its value at zero is $y$. This gives the positive phase above. [Generator graph](HamiltonianLine.lean) · [Real-time proof](PhaseLine.lean)

## 2. One time–space plane

For every $a>0$ define a timelike vector

$$
r(a)=(1+a^2,\,1-a^2,\,0,\,0).
$$

Its signed proper-time scale is $2a$. Indeed the corresponding velocity is $(1-a^2)/(1+a^2)$, of magnitude below one. Rescale the boosted unit time direction by $2a$ to get $r(a)$. An eigenvector for the ordinary time subgroup would therefore supply one vector $y_a$ of the same norm on each of these axes,

$$
U(s\,r(a))y_a=e^{\mathrm i m(2as)}y_a .
$$

For three distinct positive parameters $a,b,c$, take signed coefficients

$$
(s,t,u)=K(b^2-c^2,\ c^2-a^2,\ a^2-b^2),\quad
K=\frac{\pi}{2m(a-b)(b-c)(c-a)} .
$$

Then $s r(a)+t r(b)+u r(c)=0$ by expansion. But the signed clock sum $2as+2bt+2cu$ equals $\pi/m$. The product of the three phases is $-1$. These are translations with signed parameters. The diagram does not prescribe a physical round trip. [ThreeClocks](ThreeClocks.lean)

## 3. Why three close copies cannot exist

If $V$ is an isometry and $Vw=pw$ with $|p|=1$, then $\|Vx-px\|\le 2\|x-w\|$. Apply this with $x=y_a$ along the three directions. The first error vanishes. The translation operators multiply to the identity and their proposed phases multiply to minus one. The triangle inequality forces

$$
2\|y_a\|\le 2\|y_a-y_b\|+2\|y_a-y_c\|.
$$

The countable total list together with the vacuum makes the Hilbert space separable. Cover it by countably many balls of radius $\|y\|/6$. Among the uncountably many choices of parameter, three distinct choices must land in one ball. Their pairwise distances are less than $\|y\|/3$, contradicting the inequality.

[ThreeClose](ThreeClose.lean) proves separability and the selection of three parameters. [NoChorus](NoChorus.lean#L45) proves the contradiction. [FullValue](FullValue.lean) applies it to the pair test.

## The dial

The three displayed parameters are $1/s,1,s$, with $s>1$ and $m=\pi$. Signed times are $-s/(s-1)^2$, $1+2s/(s-1)^2$, $-s/(s-1)^2$. At $s=2$ they are $-2,5,-2$. The three phase counts are $-1,\,5/2,\,-1$ cycles. They add to half a cycle for every slider setting.

## Unresolved

The paper's conditional time and boost inputs must apply to the proposed physical continuum model. This argument establishes no lower bound by symmetry alone. It removes the normalizable-state exception from the numerical transfer once there is evidence of movement.
