import Build

/-! A single turn cannot charge more than a local multiple of the squared
distance to any profile unchanged by that turn. -/
open MeasureTheory BothTurns
noncomputable section
namespace Guard

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem cap (μ : Measure X) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {w : X → ℝ} (cw : Continuous w) (wp : ∀ x, 0 < w x) (h : X) {R : ℝ}
    (cmp : ∀ x, w (h⁻¹*x) ≤ R*w x) (f y : C(X,ℝ))
    (fixed : ∀ x, y (h*x) = y x) :
    AfterStep.stepEnergy μ w f h ≤ 2*(1+R)*(∫ x, w x*(f x-y x)^2 ∂μ) := by
  let d := fun x => f x - y x
  have cd : Continuous d := f.continuous.sub y.continuous
  have shift : (∫ x, w x*(d (h*x))^2 ∂μ) = ∫ x, w (h⁻¹*x)*(d x)^2 ∂μ := by
    have eq := integral_mul_left_eq_self (μ:=μ) (fun x => w x*(d (h*x))^2) h⁻¹
    simp only [mul_inv_cancel_left] at eq
    exact eq.symm
  have le : (∫ x, w x*(d (h*x))^2 ∂μ) ≤ R*(∫ x, w x*(d x)^2 ∂μ) := by
    rw [shift,← integral_const_mul]
    apply integral_mono (int μ (by fun_prop)) (int μ (by fun_prop))
    intro x
    exact (mul_le_mul_of_nonneg_right (cmp x) (sq_nonneg (d x))).trans_eq (mul_assoc _ _ _)
  have i : Integrable (fun x => w x*(d x)^2) μ := int μ (by fun_prop)
  have j : Integrable (fun x => w x*(d (h*x))^2) μ := int μ (by fun_prop)
  have step : AfterStep.stepEnergy μ w f h ≤
      ∫ x, 2*(w x*(d x)^2 + w x*(d (h*x))^2) ∂μ := by
    unfold AfterStep.stepEnergy
    apply integral_mono (int μ (by fun_prop)) ((i.add j).const_mul 2)
    intro x
    change w x*(f x-f (h*x))^2 ≤ 2*(w x*(d x)^2 + w x*(d (h*x))^2)
    have eq : f x - f (h*x) = d x - d (h*x) := by unfold d; rw [fixed]; ring
    rw [eq]
    linarith only [mul_nonneg (wp x).le (sq_nonneg (d x + d (h*x)))]
  rw [integral_const_mul,integral_add i j] at step
  change AfterStep.stepEnergy μ w f h ≤ 2*(1+R)*(∫ x, w x*(d x)^2 ∂μ)
  linarith only [step,le]

#print axioms cap
end Guard
