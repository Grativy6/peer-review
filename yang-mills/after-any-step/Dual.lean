import Contrast
import Room
/-! A volume-independent cost on each link, using only a local density ratio. -/
open MeasureTheory BothTurns AllAtOnce Pool RareResponse
open scoped ComplexOrder
noncomputable section
namespace AfterStep
set_option maxHeartbeats 1300000
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
  [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (s : Set X)

theorem lower {q g f : X → ℝ} (cq : Continuous q) (pos : ∀ x, 0 < q x)
    (cg : Continuous g) (cf : Continuous f) (ok : Fixed s f)
    {P : ℝ} (hp : 0 < P) (k : ℝ) :
    2 * k * (∫ x, f x * g x ∂μ) - k^2 / P * (∫ x, q x * (f x)^2 ∂μ) ≤
      P * ∫ x, (avg s g x)^2 / avg s q x ∂μ := by
  have ok₂ : Fixed s (fun x => (f x)^2) := fun h hk x => congrArg (fun y : ℝ => y^2) (ok h hk x)
  have c1 := smooth s cg
  have c2 := smooth s cq
  have p2 := avg_pos s cq pos
  have ct : Continuous (fun x => P * ((avg s g x)^2 / avg s q x)) :=
    continuous_const.mul ((c1.pow 2).div c2 fun x => (p2 x).ne')
  simp_rw [mul_comm (q _) (_ ^ 2)]
  rw [← project μ cg cf ok,← project μ cq (f:=fun x => f x^2) (cf.pow 2) ok₂,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul]
  have ia : Integrable (fun x => 2*k * (f x * avg s g x)) μ := int μ (by fun_prop)
  have ib : Integrable (fun x => k^2/P * (f x^2 * avg s q x)) μ := int μ (by fun_prop)
  rw [← integral_sub ia ib]
  apply integral_mono (ia.sub ib) (int μ ct)
  intro x
  change 2*k * (f x * avg s g x) - k^2/P * (f x^2 * avg s q x) ≤ P * _
  have px := p2 x
  field_simp
  linarith only [sq_nonneg (P*avg s g x - k*f x*avg s q x)]

def sizeSq (Ω : C(X,ℂ)) (f : X → ℝ) := ∫ x, weight Ω x * (f x)^2 ∂μ

theorem row_credit (Ω : C(X,ℂ)) (op : ∀ x, 0 < Ω x)
    (h : X) {R : ℝ} (hr : 1 ≤ R) (localR : ∀ x, weight Ω (h⁻¹*x) ≤ R * weight Ω x)
    {l f : X → ℝ} (cl : Continuous l) (cf : Continuous f) (ok : Fixed s f) (k : ℝ) :
    2*k * swing μ Ω f h l - k^2 * R * sizeSq μ Ω f ≤
      AllAtOnce.price * rowValue μ Ω (Real.exp 1) h s l := by
  let C := Real.exp 1
  have cw := wc Ω
  have w x := wpos Ω x (op x)
  have cp : 0 < C := Real.exp_pos _
  let q := costWeight (weight Ω) h C
  have cq : Continuous q := by unfold q costWeight; fun_prop
  have pos (x) : 0 < q x :=
    mul_pos (by positivity) (add_pos (w _) (mul_pos cp (w _)))
  have hi (x) : q x ≤ AllAtOnce.price * R * weight Ω x := by
    have u := shift_price cp.le hr (w x).le (localR x)
    apply (mul_le_mul_of_nonneg_left u (show 0 ≤ 1+C by positivity)).trans
    exact le_of_eq (by unfold AllAtOnce.price C; ring)
  have cd : Continuous (Pool.diff Ω h l) := by unfold Pool.diff; fun_prop
  rw [Pool.response]
  apply le_trans _ (lower μ s cq pos cd cf ok price_pos k)
  apply sub_le_sub le_rfl
  unfold sizeSq
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_mono (int μ (by fun_prop)) (int μ (by fun_prop))
  intro x
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hi x) (sq_nonneg (f x)))
    (div_nonneg (sq_nonneg k) price_pos.le)).trans
  have u := price_pos
  exact le_of_eq (by field_simp)

#print axioms lower
#print axioms row_credit
end AfterStep
