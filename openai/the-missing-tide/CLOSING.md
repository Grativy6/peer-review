# What the compass already knows

**Review 22 · Closing note on OpenAI’s Newtonian papers · 1 January 2027**

[Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · AI-assisted review

[Five-paper report](report.md) · [Manuscript fingerprints](sources.json) · [Five-body test](compass/README.md)

A close group of three bodies has to aim a departing pair toward a distant encounter. To do that, it uses the tides raised by the other bodies. Chris Pang asked a question about the compass in this construction. **When the calculation chooses between two mirror images, where did it learn which one to choose?**

We traced the answer from Paper I into Paper III. The launch supplies a sign for each distant body. The decoder uses it, and the final correction keeps that choice. We found no circularity in this step. We also found an example showing why the authors need both powers in their estimate of how measurement errors grow.

We reviewed the [December 29 manuscripts in family 391](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/history.md#december-31-2026). This note closes our review of selected arguments. The five main theorems have not been independently verified here.

## 1. Where the sign enters

The compass pole is the direction of the triple’s angular momentum. Imagine a distant body moving through the plane perpendicular to that pole. Two reflected paths can produce the same angular readings even when one body is heading up and the other down. [Paper III’s first reconstruction theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L408-L420) explicitly allows a separate reflection at each site.

| Step | Evidence in the manuscripts | What follows |
|---|---|---|
| Prepare the launch | [Paper I chooses a roll](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex#L3254-L3278) that avoids finitely many bad alignments. A nonzero transverse component has a margin against the allowed errors. | The construction can prescribe which way the transverse motion points along the pole. |
| Pass the information forward | [Paper I’s order of measurement](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex#L13221-L13231) lists the signs and site order among the inputs available before inversion. | Reading the sign does not require the velocity that is about to be reconstructed. |
| Choose a path | [Paper III specifies the signs](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L840-L850) and [uses them in the inverse](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L10534-L10559). | The sign selects one of the two reflected paths, even at zero height. |

The distinction matters. Knowing which way is north does not tell us whether a particular body is moving north.

## 2. What the correction can check

Let $Y(v)$ be the full set of readings predicted for state $v$, let $y$ be the observed readings, and let $H_s$ reconstruct a state using the prescribed signs $s$. [The correction in Paper III](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L10566-L10602) stops changing its guess when

$$
H_s(Y(v))=H_s(y).
$$

Hold the physical program, calibration, site order and data fixed. Flip only the decoder’s choice at one site. The [formula for the vertical coordinates](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L592-L605) reflects those coordinates on **both** sides of the equality. The equality therefore has exactly the same truth value wherever both formulas apply.

A zero residual in this comparison cannot independently certify the supplied sign. The iterates and their allowed neighborhoods can change. The authors’ uniqueness argument fixes the settings throughout, so the cancellation gives no counterexample to their claim.

It also leaves open whether the raw readings distinguish the candidates. [The actual measurement array](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L10166-L10185) contains more than the selected angular components. That distinction is why we checked a physical example separately below.

## 3. How badly can a small error matter?

[Paper III’s stability proposition](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L573-L620) bounds the first and second derivatives of the reconstruction by constants times $h^{-2}$ and $h^{-4}$, respectively. Here $h$ is the scale of the transverse speed. We tried to improve those powers. **Both are attained on exact data** in the proposition’s unknown-mass setting.

For example, two valid one-site inputs can differ in only one measured number. The recovered horizontal coordinate changes from $1/2$ to $4/7$ in both rows.

| Transverse scale $h$ | Change in that reading | Change in the recovered coordinate |
|---|---:|---:|
| $1/10$ | $1/60$ | $1/14$ |
| $1/100$ | $1/6000$ | $1/14$ |

The body continues moving at nonzero speed in the limit. It is the sideways part of its motion that disappears.

<details>
<summary>Check the example and both exponents</summary>

Use [the one-site problem of §2](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L371-L420), with the positive vertical direction fixed. For $0<h\le1$ and $|z|<1/2$ put

$$
r=\frac{1+z}{2+z},\qquad
X=\left(r,0,\frac{r}{\sqrt{1+z}}\right),\qquad
W=\left(-rh,0,rh\sqrt{1+z}\right),\qquad
T=X+W,\qquad \beta=\sqrt r .
$$

Then $|X|^2=r$, $X\cdot W=0$, and $|W|^2=r h^2(1+z)$. The component $W_3$ is positive and comparable to $h$. The normalized node and weight are both one. Position, mass and speed satisfy the required bounds. Mass varies with $z$, as permitted for this inverse.

Substitution in [the moving moment formula](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L436-L445) gives

$$
M_m(t)=\frac{(1+(1-h)t)^m}
 {((1+t)^2+h^2(1+z)t^2)^{m+1/2}} .
$$

The specified one-site array consists of $M_2,M_3$, their first derivatives and $M_2''$, all at zero. The values are one and the first derivatives are $-(m+1)-mh$. Only the real entry

$$
y=M_2''(0)=12+16h-(3+5z)h^2
$$

varies with $z$. The table compares $z=0$ and $z=1/3$. For the local derivative bounds, differentiate $X_1=r$ along this straight line in data space at $z=0$.

$$
\frac{\partial X_1}{\partial y}=-\frac{1}{20h^2},
\qquad
\frac{\partial^2 X_1}{\partial y^2}=-\frac{1}{100h^4}.
$$

These derivatives are forced on any smooth inverse agreeing with the exact data. The example concerns the geometric inverse in §2. It gives no lower bound for a fixed known mass or for every possible sensor. The spatial encounter itself [requires at least two exterior bodies](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L833-L850).

</details>

This explains a detail of the [application](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L10559-L10589). An error small compared with $h^2$ gets the data inside the inverse’s neighborhood. Controlling the derivative of the correction by the paper’s argument also costs the second derivative bound. The stated filter estimate and lower bound on transverse speed allow that stronger comparison when the scale exponents are sufficiently small. Our check takes [the filter lemma](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L10355-L10364) as an input.

## 4. A separate test with five bodies

Could the physical motion contain a check the projected comparison misses? We prepared two Newtonian initial states with the same inner triangle, energy, linear momentum, angular momentum and highest straight-path readings. One distant body starts on opposite sides of the plane in the two states.

In both triangles the same two arms start equal and their squared lengths start to diverge at the same rate. In one triangle the difference speeds up. In the other it slows down. The [force calculation](compass/Triangle.md) uses all five bodies. A [second test](compass/Shape.md) compares the third side at four specified stages of the triangle’s change in shape.

These tests distinguish two prepared candidates. Reflecting the **whole** experiment would preserve every length. We have not shown that Paper III’s programmed instrument records these particular observations, or that the rival states belong to the same prescribed launch patch. [Calculations, controls and replay](compass/README.md) are separate from the source review.

## 5. What a detector window can certify

The last two papers ask a different question. In their six-body Gaussian example, let $s$ be the probability of surviving until time one and $q(r)$ the probability of surviving and passing a window of radius $r$. The missed surviving probability is $s-q(r)$.

For any one positive tolerance a finite radius suffices. The issue in [Paper IV, Corollary 18.1](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026/build/main.tex#L8241-L8296) is whether one algorithm can take **any** requested precision $k$ and return a radius guaranteed to miss at most $2^{-k}$. Given such a rule, ask for precision $k+1$, then compute that finite window’s probability to within $2^{-k-1}$. Together these two errors give $s$ to within $2^{-k}$. Under the paper’s universal output law this would compute a halting probability.

We found no error in that reduction. [Paper V](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit-December-29-2026/build/main.tex#L6779-L6792) takes the semiclassical limit at fixed window size first. Its conclusion does not give the same obstruction at a fixed positive Planck parameter. See [the checks of the two papers](WINDOWS.md) for the assumptions behind the reduction.

**Our conclusion.** The sign has a documented source, the correction uses it consistently, and the stability estimate captures a genuine loss of precision. The remaining question for the instrument is whether its unprocessed readings can distinguish the reflected alternatives without that advance information.
