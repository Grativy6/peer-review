# What survives erasure?

**Six of eight edges are still live. Can you recover the eighth reading?**

[Switch the edges](https://grativy6.github.io/peer-review/eight-papers/erasure/explore.html) · [Read the arguments](PROOFS.md) · [Check the results](VERIFY.md) · [APCI client](APCIClient.lean)

Here is the entire opening puzzle. Arithmetic wraps at eleven. A source has four coordinates $(a,b,c,d)$. Every edge $t$ reads the low part $p(t)=a+bt+ct^2$. Edges 4 and 8 also add $dt^3$.

| Source | 1 | 2 | 3 | 4 erased | 5 | 6 | 7 | 8 erased |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $(0,0,0,0)$ | 0 | 0 | 0 | **0** | 0 | 0 | 0 | **0** |
| $(0,0,0,1)$ | 0 | 0 | 0 | **9** | 0 | 0 | 0 | **6** |

Whatever answer a deterministic decoder gives for edge 8, one of these sources defeats it. Indeed all eleven values are possible. No processing of the surviving readings can restore the answer.

Now **change the question**. What was the low part at 4? If $y_i$ is the reading on edge $i$, the answer is $y_1-3y_2+3y_3$. It is exact on every input.

Or **restore one edge**. The difference $y_4-p(4)=9d$ determines $d$, since $5\cdot9=1$ modulo eleven. So restoring 4 recovers 8. A one-bit supplement cannot do that. Any supplement recovering the missing field value needs at least eleven distinguishable states.

## Two ways to lose a dimension

Among the 70 ways to keep exactly four edges, 53 retain all four dimensions. Fifteen of the other 17 simply exclude both special edges. Here are the two surprises.

| Live edges | Input that agrees with zero on all live edges | Question | Answer on this input |
| --- | --- | --- | ---: |
| 1, 3, 4, 8 | $(2,1,8,1)$ | Edge 2 | 3 |
| 2, 4, 6, 8 | $(5,4,5,1)$ | Edge 1 | 3 |

Both special edges are live. Changes in the low polynomial cancel the change in $d$ at both of them. [See the determinant test](PROOFS.md#the-two-mixed-pairs).

## What this says about Paper 7

OpenAI’s [Lemma 5.2(2)](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2488-L2505) estimates the **rank** retained after arbitrary edge erasure. It allows an error term. [Christopher D. Pang’s APCI theorem](https://github.com/Grativy6/PAL-Lean-Audit/blob/421a01dff3bc001271205942cf6a140dfdc8bdce/projects/APCI/APCILeanAudit/Interface.lean#L34-L73) asks whether a **particular answer** is constant on every set of inputs with the same trace.

For a linear receipt $R$ and a linear question $T$, the difference between any two compatible answers lies in $T(\ker R)$. Every such difference occurs. Its dimension is exactly the number of additional independent scalar coordinates needed when we may choose any linear supplement. This can be much smaller than the dimension needed to reconstruct the entire source.

There is a family of examples like the one above where the retained weight tends to **twice the saturation threshold**, the normalized rank error tends to zero, and one specified answer remains entirely undetermined. [The family](PROOFS.md#arbitrarily-small-relative-loss) tests what follows from the numerical estimate alone. It is not a counterexample to the arithmetic construction.

## What the later argument needs

For the distribution estimate in [Lemma 8.3](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5111-L5125), the relevant cost is the **total length of certain kernels**. We derive an explicit bound using the cheaper half of the outgoing weight at each source. The selection can change with the costs. A small total loss suffices even when it leaves an exact question unanswered.

[Which cuts have to work?](PROOFS.md#which-cuts-have-to-work) · [What remains unverified](VERIFY.md)

*Chris Pang with Hearthline (OpenAI Codex). AI-assisted analysis, finite model, demonstration and Lean formalization. This is a conditional review of an argument in Family 387.*
