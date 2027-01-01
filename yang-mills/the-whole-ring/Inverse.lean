import Moment
open MeasureTheory Real
noncomputable section
namespace RingTime
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  (E : X → ℝ) (me : Measurable E)

/-- Work with bounded tests only. Do not assume the inverse operator
can be applied to the observed vector. -/
def Dual (M : ℝ) :=
  ∀ f : X → ℝ, Measurable f → (∀ x, 0 ≤ f x) → (∃ b, ∀ x, f x ≤ b) →
    (∫ x, f x ∂μ)^2 ≤ M * ∫ x, exp (-E x) * (f x)^2 ∂μ

def cap (n : ℕ) (x : X) := min (exp (E x)) n

include me in
theorem cap_int (n : ℕ) : Integrable (cap E n) μ := by
  apply (integrable_const (μ:=μ) (n:ℝ)).mono'
  · exact (me.exp.min measurable_const).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by unfold cap;positivity : 0 ≤ cap E n x)]
    exact min_le_right _ _

include me in
theorem clipped {M : ℝ} (pos : 0 ≤ M) (dual : Dual μ E M) (n : ℕ) :
    (∫ x, cap E n x ∂μ) ≤ M := by
  have f : Measurable (cap E n) := me.exp.min measurable_const
  refine Perimeter.costs _ _ _ pos (dual _ f (fun x => by unfold cap;positivity)
    ⟨n,fun x => min_le_right _ _⟩) ?_
  refine integral_mono_of_nonneg ?_ (cap_int μ E me n) ?_
  · exact Filter.Eventually.of_forall fun x => mul_nonneg (exp_pos _).le (sq_nonneg _)
  · filter_upwards with x
    change exp (-E x) * (cap E n x)^2 ≤ cap E n x
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),sq]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by unfold cap;positivity)

include me in
theorem inverse_moment {M : ℝ} (pos : 0 ≤ M) (dual : Dual μ E M) :
    Integrable (fun x => exp (E x)) μ ∧ (∫ x, exp (E x) ∂μ) ≤ M := by
  let f (n : ℕ) := fun x => ENNReal.ofReal (cap E n x)
  have mf (n : ℕ) : Measurable (f n) :=
    (me.exp.min measurable_const).ennreal_ofReal
  have inc : Monotone f := by
    intro i j h x
    exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h))
  have eq : (fun x => ENNReal.ofReal (exp (E x))) = fun x => ⨆ n, f n x := by
    funext x
    apply le_antisymm
    · obtain ⟨n,h⟩ := exists_nat_gt (exp (E x))
      apply le_iSup_of_le n
      exact ENNReal.ofReal_le_ofReal (le_min le_rfl h.le)
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have b : (∫⁻ x, ENNReal.ofReal (exp (E x)) ∂μ) ≤ ENNReal.ofReal M := by
    rw [eq,lintegral_iSup mf inc]
    refine iSup_le fun n => ?_
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (cap_int μ E me n)
      (Filter.Eventually.of_forall fun x => by unfold cap;positivity)]
    exact ENNReal.ofReal_le_ofReal (clipped μ E me pos dual n)
  have hi : Integrable (fun x => exp (E x)) μ := by
    refine ⟨me.exp.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => (exp_pos _).le)]
    exact b.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => (exp_pos _).le)] at b
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff pos).mp b⟩

#print axioms cap_int
#print axioms clipped
#print axioms inverse_moment
end RingTime
