# RED-QUEEN-001 · Does the Red Queen stop?

[Review 08](README.md) · [Try the curves](https://grativy6.github.io/peer-review/two-zeros/Queen.html) · [Original checks](RedQueen.lean) · [Conversion tests](Conversion.lean) · [Replay](VERIFY.md) · [**Download the Red Queen verification packet (ZIP)**](https://github.com/Grativy6/peer-review/raw/refs/heads/main/two-zeros/RED-QUEEN-001.zip)

**Verdict.** Treating the two gain parameters as numerically identical does not preserve the catalogue law in general. A change of gain makes the real polynomials agree. The intended integer parameter contract is open. This is a test of a proposed interpretation. The [upstream audit](https://github.com/enuminous/Monolithic-102-Zoo-Lean4/blob/74bf4fb6455b582a1e6a3b10ef2f08a1c33b754e/Monolithic102/ZooAudit.lean#L68-L69) already leaves the ME-062 specification open and labels ME-063 a definition.

## Find the exact definitions

- [ME-062](https://github.com/enuminous/Monolithic_102_EFMW/blob/50e5119fdf933ef3a8cbcf202ca34c503bc8c751/062.md) gives the rate. [ME-063](https://github.com/enuminous/Monolithic_102_EFMW/blob/50e5119fdf933ef3a8cbcf202ca34c503bc8c751/063.md) gives the zero-rate condition. Write $A=\beta D-\gamma\dot D$ for the effective load and hold it fixed when discussing equilibria. In the example $D$ is constant, so its derivative is zero.
- [Formalized.lean, lines 174–181](https://github.com/enuminous/Monolithic-102-Zoo-Lean4/blob/74bf4fb6455b582a1e6a3b10ef2f08a1c33b754e/Monolithic102/Formalized.lean#L174-L181) defines `Monolithic102.ME062.redQueenRhs` with arguments $(h,C,K,\beta,D,\gamma,\dot D)$ in that order. [Scalar is Int](https://github.com/enuminous/Monolithic-102-Zoo-Lean4/blob/74bf4fb6455b582a1e6a3b10ef2f08a1c33b754e/Monolithic102/Formalized.lean#L14). The adjacent `ME063.equilibrium` tests whether a supplied rate equals zero. No upstream theorem asserting the equivalence under review is needed.
- [The separate real formulation](https://github.com/enuminous/Aristotle-102-Monolithic-Lean/blob/7555c5bdd133ac13c60fa06b17b6fa2e84feebca/RequestProject/Coherence.lean#L84-L119) retains division by capacity. It places the parameters in a different order and proves the real-root threshold for positive $\alpha,K$.

The two rates, with the second extended to a polynomial on the reals for comparison, are

$$
F(C)=\alpha C(1-C/K)-A,\qquad
G(C)=h C(K-C)-A.
$$

## The integer-capacity family

Use any integer $K\ge2$. Set $\alpha=h=\beta=\gamma=1$, $C=1$, $D=K-1$ and $\dot D=0$.

The exact upstream call `ME062.redQueenRhs 1 1 k 1 (k-1) 1 0` returns zero. In the catalogue, for **every real** $C$,

$$
4K F(C)=-\big((2C-K)^2+K(3K-4)\big)<0 .
$$

So no real state is stationary at those source parameters. The [paired theorem](Conversion.lean) is `RedQueen.capacity_family`. Its two inputs are `stationary_helper` and `strict_decline` in [RedQueen.lean](RedQueen.lean).

Take $K=2$. Then $G(C)=-(C-1)^2$ and $F(C)=-((C-1)^2+1)/2$. The first has a double root at 1. The second is always negative. The double-root statement concerns the real extension of the helper. The integer code makes a pointwise calculation.

## Which gain did the caller mean?

For $K\ne0$, factor the difference.

$$G(C)-F(C)=(h-\alpha/K)C(K-C).$$

At 0 and $K$ the rates agree for **every** choice of gains. A suite testing only these endpoints can look perfect while missing every interior mismatch. A single state away from both endpoints determines the required conversion when all other arguments are held fixed. For agreement over all real states, $h=\alpha/K$ is necessary and sufficient. With equal gains, agreement at an interior state is possible when the gain is zero or the capacity is one.

The [candidate interface](Conversion.lean) keeps two choices explicit.

| Contract | Exact test |
| --- | --- |
| Real gain conversion | `helperGain` computes $\alpha/K$ with nonzero $K$ required by the theorem. `gain_correct` and `universal_iff` check both directions of the calibration question. |
| Keep the existing integer gain argument | `checkedGain` returns an integer $h$ exactly when $K>0$ and $\alpha=Kh$. `accepts_gain` verifies the actual call on success. A non-divisible gain stays unrepresented. |
| Preserve all integral inputs at positive capacity | `checkedRate` returns $(N,K)$ where $N$ is the helper applied to $(\alpha,C,K,K\beta,D,K\gamma,\dot D)$. `exact_rate` proves $N/K=F(C)$. `zero_iff` and `sign_iff` prove the zero and positive tests. |

For $(\alpha,K)=(1,2)$, integer division of the gain would give 0. The exact gain is $1/2$. Keeping the numerator gives the pair $(-1,2)$ in the example. For $(2,2)$ the exact gain 1 is representable and the pair becomes $(0,2)$. Both executable functions reject nonpositive capacities. A numerator in isolation changes the units of a rate. Keep the denominator for time evolution.

## Three answers behind one output

Fix $K=2,C=1,\beta=\gamma=1,\dot D=0$ and assign the same numerical gain to both equations.

| Gain | Disorder | Returned integer | Catalogue rate |
| ---: | ---: | ---: | ---: |
| 4 | 1 | 3 | +1 |
| 6 | 3 | 3 | 0 |
| 8 | 5 | 3 | −1 |

Even with all gains fixed, at $\alpha=h=K=4,\beta=\gamma=1,\dot D=0$ the states $(C,D)=(1,1)$ and $(2,5)$ both return 11. Their catalogue rates are +2 and −1. The integer **alone** cannot settle the sign. Retaining the inputs lets a reader recompute it. See `three_signs`, `fixed_coefficients` and `no_growth_reader`.

## At the merger

For $\alpha,K>0$, a real stationary point of the catalogue exists exactly when $A\le\alpha K/4$, as in the [existing proof](https://github.com/enuminous/Aristotle-102-Monolithic-Lean/blob/7555c5bdd133ac13c60fa06b17b6fa2e84feebca/RequestProject/Coherence.lean#L94-L119). If one additionally requires $0\le C\le K$, the condition becomes $0\le A\le\alpha K/4$. This last restriction is a separate question tested by `bounded_equilibrium`.

At equality, put $b=K/2$, $q=\alpha/K$ and $u=C-b$. For fixed load,

$$
\dot u=-q u^2,\qquad u(t)=\frac{u_0}{1+q u_0 t}.
$$

A positive displacement decreases to zero. The center stays fixed. For $-b<u_0<0$, the solution moves away from the center and reaches $C=0$ at $T=(b+u_0)/(-q u_0 b)$ before the denominator vanishes. The polynomial vector field is locally Lipschitz, so the explicit trajectory describes the local dynamics. This is one-sided stability. The [follow-up](After.lean) checks the algebra, trajectory derivative, upper bound and limit, and lower hitting time. Local uniqueness is a standard written step outside that file.

For the helper extension with $h>0$ the corresponding load threshold is $hK^2/4$. The two thresholds agree under the gain conversion. Neither algebraic comparison supplies environmental dynamics, an empirical calibration or a physical interpretation.
