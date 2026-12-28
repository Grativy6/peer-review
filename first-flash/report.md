# Summary

John Bardeen and Walter H. Brattain, [*The Transistor, A Semi-Conductor Triode*](https://doi.org/10.1103/PhysRev.74.230), Physical Review **74**, 230–231 (1948). Review 16 · 28 December 2026.

[Puzzle](README.md) · [Graph replay](VERIFY.md) · [Sensor theorem](proof.md) · [For Engineering](PECAN.md)

**The letter supports a useful distinction between current gain, power gain and operating frequency.** Figure 2 also lets us test a consequence of its approximate feedback equation. Three cuts through the drawing give a spread too large to disappear in the stated pixel sensitivity test. This quantifies the cost of imposing an exact constant on those cuts. We found no basis for rejecting the authors’ observation of amplification.

We examined the complete two-page letter and both figures in the [archived scan](https://www.eletrica.ufpr.br/mehl/materiais/documentos/PhysRev.74.230.pdf). Neighboring letters sharing the pages are outside the review. This was sequential AI-assisted self-review by Hearthline for Chris Pang. No separate referee or special model settings were requested. No laboratory tests, raw device measurements or independent kernel runs were available.

# Main mathematical concerns

No demonstrated contradiction of the paper’s central result. The main qualification concerns the precision of equation (1) on [p. 231](https://www.eletrica.ufpr.br/mehl/materiais/documentos/PhysRev.74.230.pdf#page=2). The authors introduce it with “To a close approximation”. They report no tolerance, residual norm or fit domain sufficient to test a quantitative accuracy claim.

Let $I_e=f(V_e+R_F I_c)$. Choose two solid $V_e$ contours at one fixed horizontal coordinate $I_e$ in [Figure 2](https://www.eletrica.ufpr.br/mehl/materiais/documentos/PhysRev.74.230.pdf#page=1). If the relation is treated as exact and $f$ is injective on the relevant branch, equal emitter currents require

$$
V_{e,2}-V_{e,1}=R_F(I_{c,1}-I_{c,2}).
$$

This result requires no estimate of $f'$ or differentiation of a noisy line. It does require that inverse-branch assumption. The Lean theorem [vertical_step](Paper.lean) makes it explicit.

All three selected pairs represent a 200 mV step. The ordinate spans approximately 914 pixels for 5 mA in the specified raster. Using midpoints of the ink at each crossing gives the following estimates.

| Approx. emitter current | Solid contours | Vertical gap | Implied feedback |
| ---: | --- | ---: | ---: |
| 0.75 mA | 0.3 → 0.5 V | 351 px | 104 Ω |
| 1.77 mA | 0.3 → 0.5 V | 405.5 px | 90 Ω |
| 2.37 mA | 0.5 → 0.7 V | 472.5 px | 77 Ω |

Even the first two compare the same contour labels. We chose legible slices and did not sample the chart uniformly. Treat the differences as printed-curve observations. The original measurement uncertainties, interpolation choices and residuals in the current variable are unavailable.

## What error is unavoidable on these readings?

Let $g_i$ be twice the vertical gap in pixels, so the integers are 702, 811 and 945. For one common vertical scale, set $k=5R_F/(2\cdot914)$ in mV per half pixel. We minimize $\max_i |200-kg_i|$. For extreme gaps $x\le y$, requiring both errors to be at most $e$ gives

$$
200(y-x)\le e(x+y).
$$

Multiply the first upper residual by $y$ and the second lower residual by $x$ and add. The coefficient cancels. Choosing $k=400/(x+y)$ attains the bound, with every intermediate gap inside it.

The optimum is **$1800/61$ mV**, about **29.5 mV**, at an equivalent $R_F$ of about 89 Ω. Allowing each selected crossing to move ten pixels vertically still leaves a lower bound $32600/1647$ mV, about 19.8 mV. [Paper.lean](Paper.lean) checks both statements. The ten-pixel allowance is our stress test. It has no statistical confidence level.

These are errors in the **predicted voltage difference** for fixed measured current gaps. They do not bound the historical error in emitter current. To translate residuals would require a controlled inverse response and raw observations.

# Other mathematical concerns

At fixed collector voltage, $\alpha$ is the local slope of a dashed curve in Figure 2. Our vertical cuts compare **solid** curves at fixed emitter current and answer a different question. A change in collector current can exceed the injected change while the base circuit also supplies current. The ratio of two DC values need not equal the small-signal slope.

For a differentiable local branch of the idealized equation, let $g=f'(V_e+R_F I_c)$. At fixed $V_c$ the differential relation becomes

$$
(1-gR_F\alpha)\,dI_e=g\,dV_e.
$$

The inversion for a finite incremental response requires a nonzero denominator. Positive feedback can make the inversion sensitive. This static calculation alone establishes no dynamic stability margin. A load that moves the collector voltage also changes the derivative being taken.

# Exposition and organization

The schematic fixes the current directions. The solid and dashed curve families make it possible to ask which variable was held fixed. A teaching edition would benefit from one worked vertical cut, one tangent at constant $V_c$, and a statement of the valid bias range of the approximation.

# Claim and scope assessment

On [p. 231](https://www.eletrica.ufpr.br/mehl/materiais/documentos/PhysRev.74.230.pdf#page=2) the authors report power gain exceeding 20 dB in the illustrated circuit and amplifier operation up to 10 MHz. A power gain of 20 dB corresponds to a power ratio of 100. The two reports do not specify the gain at 10 MHz for one stated device, load and bias. Neither gives phase, a complete bandwidth curve, a pulse-width threshold or an observer recovery time. We found no claim in the paper that they do.

The paper presents a proposed surface-layer explanation and points to separate experiments. We evaluated the reported relations, without treating a single DC plot as evidence selecting a unique microscopic mechanism. The [three-tap demonstration](proof.md) is our separate question about what even stronger measurements would permit one to infer.

# Questions for the authors

The key archival question is whether raw paired bias readings, a fit interval and measurement uncertainties survive for Figure 2. For the gain and frequency observations, was a common device and operating point used? An answer would change what can be inferred jointly.

# Suggested revisions

An annotated edition could distinguish the residual in $I_e$ from the residual in an inferred voltage difference. A small table showing the load, bias, frequency and power reference for each test would make the gain reports more useful for replication.

# Overall assessment

The amplifier report survives this check. The feedback description is useful as a local approximation. Its printed curves make a good exercise in how much accuracy a downstream model can ask of a historical figure. The PECAN application is a proposed synthetic test of event capture, with no hardware result claimed.
