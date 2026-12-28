# Page 13 of the Ultimate-L preprint

**Focused proof review · Review 17 · Chris Pang with Hearthline · 28 December 2026**

[Manuscript, p. 13](https://arxiv.org/pdf/2612.36019v1#page=13) · [Detailed argument](report.md) · [Source record](sources.md) · [Lean replay](VERIFY.md) · [Download the review and Lean files (ZIP)](https://github.com/Grativy6/peer-review/raw/refs/heads/main/universal-set/tower-sealing.zip)

**Target.** Does the closing argument of Alejandro Poveda’s Lemma 2.17 establish the two rank inclusions using the displayed formulas in Claims 2.17.3–4?

**Verdict on these steps.** We find the argument incomplete as printed. The first issue occurs when identifying the uncollapsed set. The pointwise image of the collapsed submodel is needed. The next displayed filter formula also needs a containment test. In the reverse inclusion, a literal reading that bounds the ranks of the raw names on both sides is too strong.

These findings concern two claims in [arXiv:2612.36019v1](https://arxiv.org/abs/2612.36019v1). We have no counterexample to the intended equality of rank segments. The claims appear amenable to local corrections, conditional on earlier parts of the proof. This review does not decide Tower Sealing or Woodin’s Ultimate-L conjecture.

## What prompted the check?

A [public reader comment](https://www.reddit.com/r/mathematics/comments/1yruw0d/comment/19uk873fln8wy/) relayed an automated concern and explicitly singled out these two claim numbers. That prompted our choice of target. The evidence below comes from reading the formulas and reconstructing the implications. The [author’s publication list](https://alejandropovedaruzafa.com/publications/) describes the paper as submitted. We found no direct request from the author for this review.

## Three lines worth checking

| Place | As read | What the argument needs |
|---|---|---|
| 2.17.3, inverse collapse | Apply the inverse collapse to the collapsed set. | Take the **range of the restriction** furnished by 2.17.1. |
| 2.17.3, recovery of $H$ | A candidate agrees with the union below its own cutoff. | Require **also that the candidate be contained in the union**. The [obstruction](report.md#why-the-shorter-test-can-fail) uses the paper’s two forcing notions. |
| 2.17.4, rank bound | Under the raw-name interpretation, both sides use low names. | Use low names for the small tower forcing on the left. Evaluate these in $V[H]$ and retain the rank bound on the resulting objects. |

## A four-rank check by hand

A forcing with one condition does nothing to the universe. Even so, the rank of its label matters to the rank of a written name.

Use ordinary Kuratowski pairs. With the empty set as the sole condition, the one-pair name $\{\langle\varnothing,\varnothing\rangle\}$ has rank 3. Its value is $\{\varnothing\}$, of rank 1.

Now label the same one-condition order by a set of rank 4, for example four nested singletons starting at the empty set. The corresponding one-pair name still evaluates to $\{\varnothing\}$. No name of rank below 4 can do that. An active pair would have to contain the condition down its membership chain, which is impossible at that rank.

[Control.lean](Control.lean) checks this example on Mathlib’s ZF sets. The example diagnoses an interpretation of the notation. The [actual rank comparison](report.md#the-reverse-inclusion) uses the paper’s own forcing conditions.

## Scope of the verification

Six Lean modules establish local set-theoretic implications, including an explicit recursive valuation, the conditional recovery test and a conditional bounded-name argument. The application to Poveda’s models is a written argument. The formal files do not construct elementary submodels, a stationary tower, a generic ultrapower or the paper’s embeddings. See [the dependency table](report.md#obligation-table) before citing the checks.

Chris Pang directed the review. Hearthline (OpenAI Codex) developed the written arguments, wrote the Lean files and ran the checks. This is an AI-assisted working review. No independent expert sign-off, author endorsement or journal decision is implied.
