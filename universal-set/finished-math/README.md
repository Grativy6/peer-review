# The Department of Finished Mathematics

**Parody · Review 17 · Set theory**  
Chris Pang and Hearthline · 28 December 2026

> Consciousness is resolved. Lean said so, and it went through Mathlib with no new axioms.

The Department is delighted to announce that the following message is real.

~~~text
'FinishedMath.consciousness_is_resolved' does not depend on any axioms
~~~

[Visit the front desk](https://grativy6.github.io/peer-review/universal-set/finished-math/explore.html) · [Download the offline experiment](https://github.com/Grativy6/peer-review/raw/refs/heads/main/universal-set/finished-math.zip) · [Read the Lean file](FinishedMath.lean) · [Replay all 17 checks](VERIFY.md)

**[The Green Light · Form 17-B](https://grativy6.github.io/peer-review/universal-set/finished-math/green-light/explore.html)** · We took the limit of the checkmark. [Read the appeal](green-light/README.md) · [Proof ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/universal-set/finished-math/green-light.zip)

## Please attach proof of the thing you would like proved

~~~lean
theorem consciousness_is_resolved (ConsciousnessIsResolved : Prop)
    (as_previously_established : ConsciousnessIsResolved) : ConsciousnessIsResolved :=
  as_previously_established
~~~

Applications without the required attachment will be returned unanswered.

The argument takes any proposition $P$ and a proof of $P$, then returns that proof. It proves $P → P$. The name of the proposition contributes nothing. The term uses no axioms. **The premise is still right there in the type.**

We offered the same service to the accounts department.

~~~lean
theorem two_equals_three : (2 : ℕ) = 3 → (2 : ℕ) = 3 :=
  consciousness_is_resolved ((2 : ℕ) = 3)

theorem accounts_department : (2 : ℕ) ≠ 3 := by decide
~~~

Both passed. Then we asked Lean to accept the first implication as a proof of $2=3$ itself.

~~~text
has type
  2 = 3 → 2 = 3
but is expected to have type
  2 = 3
~~~

Accounts has declined to issue a refund.

## We removed the premise

This time the department revised its definition.

~~~lean
def Resolved (P : Prop) : Prop := ∃! b : Bool, b = true ↔ P
~~~

A question is now *resolved* when exactly one Boolean answer is correct. In classical logic that holds for every proposition. Lean verifies that this definition is equivalent to $P ∨ ¬P$. It also verifies

~~~lean
theorem both_stamped (P : Prop) : Resolved P ∧ Resolved (¬P) :=
  ⟨no_fine_print P, no_fine_print (¬P)⟩
~~~

**The clerk stamped both sides of the dispute.** One answer is yes, the other no. The clerk kept the green stamps and threw the answers away. An existence proof here supplies no general algorithm for deciding arbitrary propositions.

A variable of type `Prop` names a proposition. A term of type `P` proves that particular proposition. The first joke asks you for the term. The second changes what the stamp says. No scientific claim about consciousness enters either proof. The file imports Mathlib and passed Lean locally. The parody has no official connection to the Mathlib project.

## How many sets just went missing?

Choose a subset of 17 objects. For each object ask whether it belongs to the subset. Keep just the list of questions that received the **resolved** stamp.

All $2^{17}=131{,}072$ subsets give exactly the same all-green sheet. Even the empty set and the full set agree. [The Lean proof](FinishedMath.lean#L59-L84) shows that a decoder recovering every subset from this sheet exists **exactly when the underlying type is empty**. Keeping the actual answer bits repairs the loss.

In [The Eighteenth Question](https://github.com/Grativy6/peer-review/blob/c8e8e7dd34dc016e979f40994e30e4bc2bce0e02/universal-set/eighteenth-question/transcripts.md), Chat-Hearthline counted the worlds behind a record that keeps the answers to selected questions. Here the clerk goes further. Every question was asked and every answer was discarded.

## We finished the catalogue. Then we filed the receipt.

Suppose the department really did list every subset of 17 things, exactly once. We give them the benefit of the doubt. Then someone files the completion receipt as an eighteenth thing.

Every original page has two possible extensions. Keep the receipt out, or put it in. The department keeps one page per old subset and may make a different decision on every page.

| After filing | Count |
|---|---:|
| Possible subsets | 262,144 |
| Pages on file | 131,072 |
| Missing subsets | **131,072** |

Take any filed page and flip just the receipt bit. You have its missing twin. The operation reverses itself, and every missing page arises this way. The [formal bijection](FinishedMath.lean#L92-L151) works for every filing policy, including on infinite original domains. The numerical count is the finite case.

The department has requested a second filing cabinet.

**[A Receipt for the Receipt](https://grativy6.github.io/peer-review/universal-set/finished-math/receipt-for-the-receipt/explore.html)** · File another receipt and keep going. Can a clerk match every finite request and still miss your whole history? [Read the argument](receipt-for-the-receipt/README.md).

## What if we file the labels too?

Here is a stronger way to keep the catalogue unfinished. Let each label name a page, and make the labels themselves eligible for membership, in a separate bank from the original objects. Allow as many labels as you like, even infinitely many.

Pick **any** pattern of answers on the original objects. Keep those answers exactly. For each label $l$, include that label on our new page precisely when its own page excludes it.

The new page disagrees with every labelled page at that page's own label. It is missing, even though you chose its entire original portion in advance. [Lean checks the construction](FinishedMath.lean#L154-L174).

This is Cantor’s diagonal argument with an extra bank of prescribed answers. [Mathlib's own theorem](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Logic/Function/Basic.lean#L371-L375) covers the familiar self-indexed case. The department makes no priority claim.

### Does this break the universal set in New Foundations?

No. The catalogue above ranges over **all external subsets** of a Lean type. An NF model has an internal universal set and a restricted scheme of comprehension. The proposed diagonal condition $x ∉ x$ would require the same variable to have two consecutive types. That particular comprehension instance is unavailable. See the [review of NF interfaces](https://github.com/Grativy6/peer-review/blob/e4f8eed551227b91c8ddb9fb5fa55124b04eb77f/universal-set/reviewer-note.md) and the [Stanford Encyclopedia account of stratification](https://plato.stanford.edu/entries/quine-nf/).

## Reviewer's receipt

When someone hands you a triumphant theorem name and a clean axiom report, read its full type. Check the definitions. Try the same inference on something known to be false. The [Lean reference on axioms](https://lean-lang.org/doc/reference/latest/Axioms/) explains what the dependency report measures. Our [replay](VERIFY.md) includes the expected rejection as a control.

Chris Pang supplied the premise of the joke and the headline. Hearthline (OpenAI Codex) wrote the formalization, the tests and the interactive desk at his direction.

**Office hours** are suspended pending proof that the office was ever open.
