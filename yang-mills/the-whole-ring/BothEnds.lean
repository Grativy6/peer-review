import Inverse
open MeasureTheory Real
noncomputable section
namespace RingTime
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  (E : X → ℝ) (me : Measurable E) (p : ∀ x, 0 ≤ E x)
  (B U : ℝ) (dual : Dual μ E (exp U)) (slow : ret μ E 2 ≤ exp (-2*B))

include me p dual slow in
theorem sandwich (s : ℝ) (hs : 0 ≤ s) (small : s ≤ 2) :
    exp (-s*U) ≤ ret μ E s ∧ ret μ E s ≤ exp (-s*B) := by
  obtain ⟨hi,c⟩ := inverse_moment μ E me (exp_pos _).le dual
  exact ⟨lower μ E p me hi U s hs c, upper μ E p me B s hs small slow⟩

include me p dual slow in
theorem crossing (s : ℝ) (hs : 0 ≤ s) (small : s ≤ 2)
    (hit : ret μ E s = 1/2) (pb : 0 < B) (pu : 0 < U) :
    log 2 / U ≤ s ∧ s ≤ log 2 / B := by
  have h := sandwich μ E me p B U dual slow s hs small
  have e : (1:ℝ)/2 = exp (-(log 2)) := by
    rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2),one_div]
  rw [hit,e,exp_le_exp,exp_le_exp] at h
  rw [div_le_iff₀ pu, le_div_iff₀ pb]
  constructor <;> linarith

include p me in
theorem later (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
    ret μ E t ≤ ret μ E s := by
  apply integral_mono (intStep μ E p me t (hs.trans ht)) (intStep μ E p me s hs)
  intro x
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) (p x))

#print axioms sandwich
#print axioms crossing
#print axioms later
end RingTime
