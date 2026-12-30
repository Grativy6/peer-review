import Reweight

/-! Charge the two weighted second moments of the mask. No pointwise cap
on its magnitude is required. The shifted cost uses the forward turn. -/
open MeasureTheory BothTurns AllAtOnce
noncomputable section
namespace RareResponse

theorem weighted_point {a b c C f g : ℝ} (ha : 0 < a) (coef : 0 < C)
    (balance : b^2 ≤ C^2*a*c) :
    a*(f-b/a*g)*(f-b/a*g) ≤ (1+C)*(a*f^2+C*(c*g^2)) := by
  have e : a*(f-b/a*g) = a*f-b*g := by
    rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ ha.ne']
  apply le_of_mul_le_mul_left _ (mul_pos ha coef)
  calc
    _ = C*(a*(f-b/a*g))^2 := by ring
    _ ≤ _ := by
      rw [e]
      have rest := mul_nonneg (mul_nonneg (show 0 ≤ 1+C by positivity)
        (sub_nonneg.mpr balance)) (sq_nonneg g)
      linarith only [sq_nonneg (C*a*f+b*g),rest]

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {p : X → ℝ} (cp : Continuous p) (pos : ∀ x, 0 < p x)

include cp pos in
theorem score_cost (h : X) {C : ℝ} (coef : 0 < C)
    (balance : ∀ x, p x ^ 2 ≤ C^2*p (h*x)*p (h⁻¹*x))
    {f : X → ℝ} (cf : Continuous f) :
    dot μ p (score p f h) (score p f h) ≤
      (1+C)*((∫ x, p x*(f x)^2 ∂μ) + C*(∫ x, p x*(f (h*x))^2 ∂μ)) := by
  let u := fun x => p (h⁻¹*(h⁻¹*x))*(f (h⁻¹*x))^2
  have cu : Continuous u := by unfold u; fun_prop
  have shift : (∫ x, u x ∂μ) = ∫ x, p x*(f (h*x))^2 ∂μ := by
    have e := integral_mul_left_eq_self (μ:=μ) (fun x => p x*(f (h*x))^2) (h⁻¹*h⁻¹)
    simp only [mul_assoc,mul_inv_cancel_left] at e
    exact e
  have cs := smooth_score cp pos cf h
  have i : Integrable (fun x => p x*(f x)^2) μ := int μ (by fun_prop)
  have k : Integrable (fun x => C*u x) μ := int μ (by fun_prop)
  rw [← shift,← integral_const_mul,← integral_add i k,← integral_const_mul]
  unfold dot
  apply integral_mono (int μ (by fun_prop)) (int μ (by fun_prop))
  intro x
  have b := balance (h⁻¹*x)
  rw [mul_inv_cancel_left] at b
  exact weighted_point (f:=f x) (g:=f (h⁻¹*x)) (pos x) coef b

#print axioms weighted_point
#print axioms score_cost
end RareResponse
