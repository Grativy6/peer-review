# Can you change coordinates on a write?

[Review 18](README.md) · [One Carrier, Many Blocks v1.0](https://doi.org/10.5281/zenodo.22778603) · [Lean proof](proofs/Carrier.lean) · [How to replay](VERIFY.md)

**Proposition 1 needs one more assumption for its displayed formula.** The ordinary identity-wired case works. The broad single-carrier representation also survives. The step that fails for a general bijection is transporting a write separately from the state on which it acts.

## Try it with one coordinate

Let the common state be 1 and the write be −2. Use the same invertible, strictly increasing coordinate change on every input,

$$
J(x)=
\begin{cases}
2x&x\ge 0,\\
x&x<0.
\end{cases}
$$

Its inverse halves nonnegative inputs and fixes negative ones. Even zero stays fixed.

| Procedure | Calculation | Returned state |
|---|---|---:|
| Change coordinates, apply the write, return | $J^{-1}(J(1)-2)=J^{-1}(0)$ | 0 |
| Transport just the write, then add | $1+J^{-1}(-2)$ | −1 |

At input −1 the same write produces a change of −2 in the common coordinates. At input 1 it produces a change of −1. The state matters. There is an even smaller affine control. With $J(x)=x+1$, input 3 and a zero write, pulling back the updated state gives 3 but the displayed write rule gives 2. For affine maps transport vectors by the inverse linear part.

## The exact criterion

In the paper $J=J_{l+1}=\iota_l\circ J_l$ and $w=\delta_l(J_l x)$. The actual state after transport back is $J^{-1}(Jx+w)$. Equality with $x+J^{-1}(w)$ holds precisely when

$$
J(x+J^{-1}w)=Jx+w.
$$

Set $w=Jy$. The identity holds for all states and writes **if and only if $J$ is additive**. On one trained trajectory it is enough to check the identity at the actual state/write pairs. The general result is about additive groups. It asks for less than real linearity and more than invertibility.

## Two ways to repair the statement

1. For the separate-write interpretation, assume invertible additive transports. In the vector-space case linear isomorphisms are a familiar sufficient choice. Their compositions are additive and the displayed recurrence follows.
2. For arbitrary bijections, retain the original state map and define the write in common coordinates by
   $$
   \widetilde\Delta_l(x)=J_{l+1}^{-1}\big(\iota_l(J_lx)+\delta_l(J_lx)\big)-x.
   $$
   Now the residual equation follows by cancellation. This is a state-dependent net increment. If the later analysis uses derivatives, check differentiability where needed separately.

Proposition 2’s closure under self-maps and Proposition 3’s telescoping sum for a strict residual recurrence remain intact. The factorization in Proposition 4 relies on the specified readout path. An unmodeled bypass would require its own input. No empirical conclusion about shared effect subspaces follows from the repaired algebra.

## Where this enters the record

See the published PDF, pp. 3–4, especially the transported write in §2.2 and the stated assumption of invertibility in Proposition 1.

The [eight Lean checks](proofs/Carrier.lean) cover the pointwise criterion, uniform equivalence, repaired formula, strict monotonicity and both examples.

## Unresolved

Whether “invertible transport” was intended to mean a linear isomorphism is an author question. Either interpretation can now be stated precisely.
