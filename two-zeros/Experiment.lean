import Limits

/-! Two ways to learn which branch was used: keep a sufficiently
discriminating earlier observation, or intervene before the inputs merge.
These are proposed experiments, not outcomes of runs with agents. -/
noncomputable section
open Function
namespace Origin.Experiment

def quiet (eps x : ℝ) : Bool := if |x| ≤ eps then true else false

/-- Sharp calibration threshold for a saved one-bit reading of the INPUT.
The next (or later) exact output is also available at a known horizon. -/
theorem cutoff {a q e : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) (he : 0 ≤ e) (n : ℕ) :
    (∃ d : ℝ → Bool → ℝ, ∀ x, d (tail a q x n) (quiet e x) = x) ↔ e < |q| := by
  rw [side_iff ha hq]
  by_cases h : |q| ≤ e
  · simp [quiet, he, h, not_lt.mpr h]
  · simp [quiet, he, h, lt_of_not_ge h]

/-- Replay from the same input, changing only the injected value. -/
theorem probe {a q r : ℝ} (ha : a ≠ 0) (diff : q ≠ r) (x : ℝ) :
    step a q x ≠ step a r x ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [apply_step,start,hx,ha,diff]
  · simp [apply_step,start,hx]

theorem intervene_from_same_start {a s t : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (diff : s ≠ t) (x : ℝ) (n : ℕ) :
    tail a (a*s) x n ≠ tail a (a*t) x n ↔ x = 0 := by
  unfold tail
  rw [all_steps ha (mul_ne_zero ha hs), all_steps ha (mul_ne_zero ha ht)]
  have h1 := pow_ne_zero (n+1) ha
  by_cases hx : x = 0
  · simp [start,hx,h1,ha,diff]
  · simp [start,hx]

theorem later_seed_invisible {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0)
    (r t x : ℝ) (n : ℕ) :
    step a r (tail a q x n) = step a t (tail a q x n) := by
  rw [tail, all_steps ha hq]
  have h := mul_ne_zero (pow_ne_zero (n+1) ha) (start_ne hq x)
  rw [apply_step, apply_step, show start r (a^(n+1)*start q x) = _ from if_neg h,
    show start t (a^(n+1)*start q x) = _ from if_neg h]

/-- Any common continuation, even one whose future tests depend on past
outputs, gets identical data from the two collided starts. -/
theorem no_adaptive_rescue {a q : ℝ} {B : Type} (ha : a ≠ 0) (hq : q ≠ 0)
    (continueFrom : (ℕ → ℝ) → B) :
    continueFrom (tail a q 0) = continueFrom (tail a q q) :=
  congrArg _ (identical ha hq)

/-- If the injected value is not known and can be any nonzero real, each
nonzero output has both a zero-start and an ordinary-start explanation. -/
theorem unknown_seed {a y : ℝ} (ha : a ≠ 0) (hy : y ≠ 0) (n : ℕ) :
    ∃ q : ℝ, q ≠ 0 ∧ tail a q 0 n = y ∧ tail a q q n = y := by
  have hp := pow_ne_zero (n+1) ha
  let q := y / a^(n+1)
  have hq : q ≠ 0 := div_ne_zero hy hp
  have h0 : tail a q 0 n = y := by
    rw [tail, all_steps ha hq]
    simp [start,q,mul_div_cancel₀ _ hp]
  exact ⟨q,hq,h0, by rw [← identical ha hq]; exact h0⟩

/-- Distinguish a documented seed SOURCE from its numerical value.
If several labels all supply the same value, a receipt of the whole
future and the fact that the seed fired cannot identify the source. -/
theorem one_tag_per_source {a q : ℝ} {I B : Type} [Fintype I] [Fintype B]
    (tag : I → B) (d : (ℕ → ℝ) → Bool → B → I)
    (ok : ∀ i, d (tail a q 0) (used 0) (tag i) = i) :
    Fintype.card I ≤ Fintype.card B := by
  apply Fintype.card_le_of_injective tag
  intro i j eq
  have h := ok i
  rw [eq,ok] at h
  exact h.symm

#print axioms cutoff
#print axioms probe
#print axioms intervene_from_same_start
#print axioms later_seed_invisible
#print axioms no_adaptive_rescue
#print axioms unknown_seed
#print axioms one_tag_per_source
end Origin.Experiment
