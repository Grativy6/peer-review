import SumOfSquares
/-! Exact change of variables under Haar measure. The score of a shift
is orthogonal to every test unchanged by that shift. -/
open MeasureTheory BothTurns
noncomputable section
namespace AllAtOnce
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {p : X → ℝ} (cp : Continuous p) (pos : ∀ x, 0 < p x)

def score (p f : X → ℝ) (h x : X) :=
  f x - (p (h⁻¹*x)/p x)*f (h⁻¹*x)

omit [CompactSpace X] [BorelSpace X] [MeasurableSpace X] in
include cp pos in
theorem smooth_score {f : X → ℝ} (cf : Continuous f) (h : X) :
    Continuous (score p f h) := by
  have np : ∀ x, p x ≠ 0 := fun x => (pos x).ne'
  unfold score
  fun_prop

include cp pos in
theorem integrate {f g : X → ℝ} (cf : Continuous f) (cg : Continuous g) (h : X) :
    dot μ p (score p f h) g = ∫ x, p x * f x * (g x - g (h*x)) ∂μ := by
  have one : Integrable (fun x => p x * f x * g x) μ := int μ (by fun_prop)
  have two : Integrable (fun x => p x * f x * g (h*x)) μ := int μ (by fun_prop)
  have three : Integrable (fun x => p (h⁻¹*x) * f (h⁻¹*x) * g x) μ := int μ (by fun_prop)
  have eq : ∀ x, p x * score p f h x * g x =
      p x*f x*g x - p (h⁻¹*x)*f (h⁻¹*x)*g x := by
    intro x
    unfold score
    have hp := pos x
    field_simp
  unfold dot
  simp_rw [eq,mul_sub]
  rw [integral_sub one three,integral_sub one two]
  have e := integral_mul_left_eq_self (μ:=μ) (fun x => p (h⁻¹*x)*f (h⁻¹*x)*g x) h
  simp only [inv_mul_cancel_left] at e
  rw [e]

include cp pos in
theorem invisible {f g : X → ℝ} (cf : Continuous f) (cg : Continuous g) (h : X)
    (same : ∀ x, g (h*x) = g x) : dot μ p (score p f h) g = 0 := by
  rw [integrate μ cp pos cf cg h]
  simp [same]

theorem bound_point {a b c C f g : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (coef : 0 < C) (hf : |f| ≤ 1) (hg : |g| ≤ 1) (balance : b^2 ≤ C^2*a*c) :
    a*(f-b/a*g)*(f-b/a*g) ≤ (1+C)*(a+C*c) := by
  have h : |f-b/a*g| ≤ 1 + b/a := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (div_pos hb ha)]
    exact add_le_add hf (mul_le_of_le_one_right (div_pos hb ha).le hg)
  have sq := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) h 2) ha.le
  rw [sq_abs] at sq
  rw [mul_assoc,← pow_two]
  apply sq.trans
  have cross : 2*b ≤ C*(a+c) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_nonneg (sq_nonneg C) (sq_nonneg (a-c)),balance]
  field_simp
  linarith only [balance,mul_le_mul_of_nonneg_left cross ha.le]

include cp pos in
theorem score_price (h : X) {C : ℝ} (coef : 0 < C)
    (balance : ∀ x, p x ^ 2 ≤ C^2*p (h*x)*p (h⁻¹*x))
    {f : X → ℝ} (cf : Continuous f) (unit : ∀ x, |f x| ≤ 1) :
    dot μ p (score p f h) (score p f h) ≤ (1+C)^2 * ∫ x, p x ∂μ := by
  let u := fun x => p (h⁻¹*(h⁻¹*x))
  have cu : Continuous u := by unfold u;fun_prop
  have total : (∫ x, u x ∂μ) = ∫ x, p x ∂μ := by
    unfold u
    simp only [← mul_assoc]
    exact integral_mul_left_eq_self _ _
  have i : Integrable (fun x => C*u x) μ := int μ (by fun_prop)
  have s := smooth_score cp pos cf h
  have b : dot μ p (score p f h) (score p f h) ≤
      ∫ x, (1+C)*(p x+C*u x) ∂μ := by
    apply integral_mono (int μ (f:=fun x => p x*score p f h x*score p f h x) (by fun_prop))
      (int μ (f:=fun x => (1+C)*(p x+C*u x)) (by fun_prop))
    intro x
    have l := balance (h⁻¹*x)
    rw [mul_inv_cancel_left] at l
    exact bound_point (pos x) (pos _) (pos _) coef (unit x) (unit _) l
  rw [integral_const_mul,integral_add (int μ cp) i,integral_const_mul,total] at b
  exact b.trans_eq (by ring)

#print axioms smooth_score
#print axioms integrate
#print axioms invisible
#print axioms bound_point
#print axioms score_price
end AllAtOnce
