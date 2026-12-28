# Where did 12 come from?

[Review 08](README.md) · [Try both histories](https://grativy6.github.io/peer-review/two-zeros/TwoStarts.html) · [Lean replay](VERIFY.md)

Start with a machine that doubles numbers. If the input is exactly zero, first replace it with twice a known seed. For seed 3, both inputs 0 and 6 produce 12, then 24 and 48. Was the seed used?

**The output is certain. Its origin is open.** This is the sense of Ω-humility used in [CLEAN PEACHES](https://github.com/Grativy6/clean-peaches#did-anyone-check-17-twice). The zero is an ordinary numerical input. The unresolved part is a question about the history.

## Which rule?

The [frozen ME-086](https://github.com/enuminous/Monolithic_102_EFMW/blob/50e5119fdf933ef3a8cbcf202ca34c503bc8c751/086.md) uses a symbolic arrow. The [integer Lean version](https://github.com/enuminous/Monolithic-102-Zoo-Lean4/blob/74bf4fb6455b582a1e6a3b10ef2f08a1c33b754e/Monolithic102/Formalized.lean#L278-L293) records zero and a scaled input in two fields. Its ME-088 combinator instead accepts a function from a type to itself. Choosing one field is an additional decision. The existing [Aristotle proof](https://github.com/enuminous/Aristotle-102-Monolithic-Lean/blob/7555c5bdd133ac13c60fa06b17b6fa2e84feebca/RequestProject/Golden.lean#L80-L96) shows that the linear scaling is invertible and sends zero to zero.

Matthew C. Wright’s [Consistency Revision 1](https://enuminous.substack.com/p/the-monolithic-equations-consistency), 11 August 2026, `41–43 and 85–88, makes the external seed explicit. We analyze that version on the real line. We write $a=\varphi_g^{23}$ and $q=as$ for the value injected from a fixed nonzero seed $s$. Define

$$
P_q(x)=\begin{cases}q&x=0,\\x&x\ne0,\end{cases}
\qquad B(x)=aP_q(x).
$$

This applies the upstream ME-088 composition to two concrete real maps. The example above uses $a=2$ for arithmetic by hand. The proof also covers the prescribed golden-ratio multiplier. The two input histories are reachable when the initial domain admits both 0 and $q$. A narrower initial domain might remove one of them.

## Exactly one ambiguous output

Assume $a,q\ne0$ and a known positive number $n$ of updates. Every output after the first is nonzero, so the exact formula is $B^n(x)=a^nP_q(x)$.

| Observed value $y$ | Compatible initial inputs | What the reader may say |
| --- | --- | --- |
| $0$ | None | Outside this model’s range |
| $a^n q$ | $0$ or $q$ | Use of the seed is unresolved |
| Any other nonzero value | $y/a^n$ | Ordinary nonzero start |

The middle row has identical **entire future sequences** in both worlds. In particular the original multiplier gives the same first output $\varphi_g^{46}s$ from 0 or $\varphi_g^{23}s$. A side observation permits exact recovery of the initial value if and only if it distinguishes those two inputs. The bit recording whether the **first** input was zero achieves this. On its true branch return zero. Otherwise return $y/a^n$. A flag overwritten on every step becomes false by the second step in both histories. [Origin.lean](Origin.lean)

If $s=0$, the map is plain scaling. If the nonzero seed is unknown and unrestricted, every nonzero output admits an ambiguous explanation for a suitable seed. Even knowing that a seed fired does not identify which person or process supplied it. Labels for sources that supplied the same number require separate evidence. [Experiment.lean](Experiment.lean)

## One bit for every step

Can we keep a single bit and make the **whole** update invertible, with one fixed machine for all times? This is a new design question using the [reversal interfaces ME-073 and ME-074](https://github.com/enuminous/Monolithic-102-Zoo-Lean4/blob/74bf4fb6455b582a1e6a3b10ef2f08a1c33b754e/Monolithic102/Formalized.lean#L230-L242). The source does not require these particular equations to be connected.

Use states $(x,b)$ with a Boolean bit initially clear. Let $S$ exchange just two states, $(0,0)$ and $(q,1)$, fixing everything else. Let $D(x,b)=(ax,b)$. Apply the exchange first.

$$U=D\circ S,\qquad U^{-1}=S\circ D^{-1}.$$

These are mutual inverses on **all** states. For $a=2,q=6$ the two paths are

```text
(0, clear)  → (12, set)    → (24, set)    → …
(6, clear)  → (12, clear)  → (24, clear)  → …
```

The exceptional tagged input $(q,1)$ goes to $(0,0)$. That supplies the missing predecessor of zero. The tagged trajectory from a fresh zero never visits that exceptional input when $a^m\ne1$ for every positive $m$. This condition holds for $a=\varphi_g^{23}>1$. Thus, for every fresh input and every $n\ge1$,

$$
U^n(x,0)=\big(B^n(x),\mathbf 1_{x=0}\big).
$$

The lift preserves the original visible dynamics for all **initially clear** states. Asking for this projection from every hidden state would be impossible, since a bijection must hit states displaying zero. One hidden label cannot separate the colliding inputs. Two suffice.

For a time-reversal symmetry, let $J$ send nonzero $x$ to $q^2/x$, fix 0 and leave the bit alone. It fixes both special states, so it commutes with $S$. It conjugates $D$ to $D^{-1}$. Consequently $T=S\circ J$ is an involution and $TUT=U^{-1}$. [Reversible.lean](Reversible.lean) constructs the actual upstream structure with both inverse laws and checks the conjugation predicate.

### Where finite memory fails

If $a^m=1$ for a positive $m$, the visible orbit from zero becomes periodic after one step and never returns to zero. If there were finitely many hidden labels, a complete state would repeat along that orbit. Reversing to the start would force a return to visible zero. This is impossible. Thus the no-return condition is necessary as well as sufficient for an autonomous reversible extension with finite memory over unbounded time.

The rule with a nonzero seed is also discontinuous at zero. Any exact realization by a continuous encoding, update and readout would be continuous by composition. Logical reversibility here imposes no physical continuity, finite-precision or energy guarantee. [Limits.lean](Limits.lean)

## A test for a reviewer

One can also distinguish the two starts without reading a saved flag. Reset to the same original input on each run. Keep every parameter and rule fixed except the seed.

| Initial state | Original seed 3 | Change to 5 before step 1 | Change to 5 only after step 1 |
| ---: | --- | --- | --- |
| 0 | 12, 24, 48 | 20, 40, 80 | 12, 24, 48 |
| 6 | 12, 24, 48 | 12, 24, 48 | 12, 24, 48 |

For distinct nonzero seeds and nonzero gain, the two runs at any common positive horizon differ exactly when the shared initial state was zero. Changing the seed after the first step cannot affect either already merged state. This experiment requires a genuine restart from the original input. Seeing two different results without that control is insufficient. These are mathematical predictions and local demonstrations, with no claim of independent agent execution.

## What does a displayed zero mean?

Suppose the **machine** uses the exact rule. The **instrument** saves just the bit $|x|\le\epsilon$ for $\epsilon\ge0$. Together with the exact later output it permits reconstruction of the start precisely when $\epsilon<|q|$. At equality both exceptional inputs trigger the flag. This is immediate from the necessary and sufficient separation condition.

Now change the machine itself to reset every input in $[-\epsilon,\epsilon]$ for $\epsilon>0$. All those real inputs collapse to a single value. No finite tag set can restore every input exactly, even at the first step. The countable sequence $\epsilon/(j+1)$ already defeats any finite set. This last conclusion is about the real line and exact recovery. A finite input grid or approximate recovery would be a different question.

[Intervention and cutoff proofs](Experiment.lean) · [Boundary tests](Limits.lean) · [Independent callers](Check.lean)
