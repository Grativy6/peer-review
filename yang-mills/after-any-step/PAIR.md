# Twelve paired claims · After Any Step

[Try the controls](https://grativy6.github.io/peer-review/yang-mills/after-any-step/explore.html) · [Question and proof](README.md) · [Replay map](MAP.md) · [Full scalar log](pair.txt)

30 December 2026 · Chris Pang requested matching Lean and Rocq proofs. Hearthline in APCI wrote the Lean proofs, reviewed and corrected drafts from Hearthline Sparks for the first two Rocq files, and wrote both versions of the finite-sum argument. The statements were compared by hand. The kernels check the proofs in their own systems. The common design gives them shared provenance.

## Time and retained share

[Peach.lean](Peach.lean) · [Pear.v](Pear.v)

Both use natural indices starting at zero and real values. Let $r_k>0$, $r_{k+1}^2\le r_k r_{k+2}$ and $r_0 c\le r_1$. Write $J_k$ for an arbitrary real reading. The first four rows use these common hypotheses. The fifth is independent of them.

| Lean | Rocq | Identical mathematical content |
| --- | --- | --- |
| propagate | every_step | $c r_k\le r_{k+1}$ for every $k$. No sign restriction on $c$ required here. |
| later | any_offset | For $c\ge0$, $r_t c^s\le r_{t+s}$ for all $t,s$, including $s=0$. |
| observed | score_offset | If $c,b\ge0$ and $br_i\le J_i$ for every $i$, then $bc^sr_t\le J_{t+s}$. |
| back | backward_cap | If $B>0$ and $dr_k\le B(r_k-r_{k+1})$, then $d\le B(1-c)$. |
| retained | retained_share | $A=J+D$, $hr_0\le A$, $D\le(1-q)A$, $q\ge0$ imply $qhr_0\le J$. This is a single-plan implication. |

## Volume and cancellation

[Room.lean](Room.lean) · [Room.v](Room.v)

All quantities are real. Rocq calls the contrast rho because R is its real type. No probabilistic or geometric meaning is assumed by the scalar files.

| Lean | Rocq | Hypotheses and consequence |
| --- | --- | --- |
| collect | volume_comparison | For $R\ge1,\lambda>0,E\ge0,t\ge0$, use $S\ge\lambda E$, $C\ge tS$, $Q\le RS$ and $J\ge2(t/R)C-(t/R)^2Q$. Then $J\ge(t^2/R)\lambda E$. |
| peak_cap | maximum_contrast | $p,x,z>0$, $y\le x$ and $x^2\le pyz$ imply $x^2\le p^2z^2$. |
| shift_price | shifted_cost | For $e,w\ge0$, $R\ge1$, $z\le Rw$ implies $w+ez\le(1+e)Rw$. |
| cancellation | cancellation | For $R,E>0$, $E\le S$, $t\ge0$, $(D-S)^2\le RSJ$ and $J<t^2 E/R$ imply $\lvert D/S-1\rvert<t$. |

## Any finite row count

[Column.lean](Column.lean) · [Column.v](Column.v)

Both define the same zero-based subtotal by recursion over rows $0,\ldots,n-1$. The letter $r$ now denotes remaining variance along a list of rows. It need not be the time sequence above.

| Lean | Rocq | Quantifiers and result |
| --- | --- | --- |
| telescope | telescope | For every $n$, $r_j\le r_{j+1}+K s_j$ at each row implies $r_0\le r_n+K\sum s_j$. |
| credits | credits | Sum the row inequalities $2a c_j-a^2 R s_j\le y_j$. |
| every_box | every_box | Fix $R\ge1,K>0,t\ge0$ before $n$. With $r_0\ge0,r_n=0$, the two row laws at $a=t/R$ and $\sum c_j\ge t\sum s_j$, obtain $\sum y_j\ge t^2 r_0/(R K)$. |

## Assumptions and limits

The recorded run used Lean 4.36.0 with Mathlib, trust zero and leanchecker, and Rocq 9.3.1 with Stdlib and rocqchk. Lean reports use at most propext, Classical.choice and Quot.sound. Rocq reports ClassicalDedekindReals.sig_forall_dec and FunctionalExtensionality.functional_extensionality_dep. No extra study axiom was introduced. These real-number proofs differ in foundational implementation. Pairing is at the level of the mathematical statements.

This pair covers the time and finite-sum mathematics. The Wilson transfer, analytic projections and links to the continuum hypotheses are Lean-only. The physical proof uses the scalar comparison directly and finite sums indexed by link types. Column gives a separate ordered-list version of the accounting. Neither compiler decides whether the missing physical alignment hypothesis holds.
