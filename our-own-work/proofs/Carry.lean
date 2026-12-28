import Mathlib

/-! P3LA v0.1 §13.3, §14. A logical check, with arbitrary predicates for
    already validated discharge evidence. No real policy or authentication.
    Tests only the isolated residual guard. -/
namespace Review18.Carry
variable {α : Type}

/-- The emptiness clause in the sample gate. -/
def guard (old new : Set α) (hasReceipt : Prop) : Prop :=
  old.Nonempty → new = ∅ → hasReceipt

/-- One possible strengthening for persistent identifiers, omitting splits. -/
def accounted (old new paid : Set α) : Prop :=
  ∀ x ∈ old, x ∈ new ∨ x ∈ paid

theorem implies_guard {a b paid : Set α} (h : accounted a b paid) :
    guard a b paid.Nonempty := by
  rintro ⟨x,hx⟩ rfl
  exact ⟨x,(h x hx).resolve_left (by simp)⟩

theorem partial_loss :
    guard ({1,2} : Set ℕ) {1} False ∧
      ¬accounted ({1,2} : Set ℕ) {1} ∅ := by
  constructor
  · simp [guard]
  · intro h
    have h2 := h 2 (by simp)
    simp at h2

theorem narrowing_needs_obligation :
    accounted ({1,2} : Set ℕ) {1,2} ∅ ∧
      guard ({1,2} : Set ℕ) {1} False ∧
      ¬accounted ({1,2} : Set ℕ) {1} ∅ := by
  exact ⟨fun _ h => Or.inl h, partial_loss⟩

theorem compose {a b c p q : Set α} (h : accounted a b p) (k : accounted b c q) :
    accounted a c (p ∪ q) := by
  intro x hx
  rcases h x hx with hb | hp
  · rcases k x hb with hc | hq
    · exact Or.inl hc
    · exact Or.inr (Or.inr hq)
  · exact Or.inr (Or.inl hp)

/-- With deletions only and no discharge, the emptiness trigger is adequate
    for every sublist of distinct IDs exactly in the subsingleton case. -/
theorem adequate_iff (a : Set α) :
    (∀ b ⊆ a, guard a b False → accounted a b ∅) ↔ a.Subsingleton := by
  constructor
  · intro h x hx y hy
    have u : ({y} : Set α) ⊆ a := Set.singleton_subset_iff.mpr hy
    have g : guard a {y} False := by simp [guard]
    have p := h {y} u g x hx
    simpa using p
  · intro small b inc g x hx
    by_cases hb : b.Nonempty
    · obtain ⟨y,hy⟩ := hb
      exact Or.inl ((small hx (inc hy)).symm ▸ hy)
    · exact False.elim (g ⟨x,hx⟩ (Set.not_nonempty_iff_eq_empty.mp hb))

#print axioms implies_guard
#print axioms partial_loss
#print axioms narrowing_needs_obligation
#print axioms compose
#print axioms adequate_iff
end Review18.Carry
