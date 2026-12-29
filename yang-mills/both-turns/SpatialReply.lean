import RowPrice

open MeasureTheory YM.Wilson
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace BothTurns
set_option maxHeartbeats 1600000
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (ν : Measure X) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
variable (K : C(X,C(X,ℂ))) (Ω : C(X,ℂ)) {r : ℝ}
    (kp : ∀ x y, 0 < K x y) (op : ∀ x, 0 < Ω x) (rp : 0 < r)
    (row : ∀ x, (∫ y, (K x y).re*(Ω y).re ∂ν) = r*(Ω x).re)

def delta (F : C(X,ℂ)) (h x : X) := ‖F (h*x) - F x‖

def toll (a : ℝ) (h x : X) := weight Ω x + a*weight Ω (h⁻¹*x)

def reply (F : C(X,ℂ)) (h : X) (a : ℝ) :=
  ∫ x, (delta F h x * weight Ω x)^2 / toll Ω a h x ∂ν

def mean (F : C(X,ℂ)) (h : X) :=
  ∫ x, delta F h x * weight Ω x ∂ν

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [IsTopologicalGroup X] [Group X] in
theorem wc : Continuous (weight Ω) := by unfold weight; fun_prop

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] in
theorem dc (F : C(X,ℂ)) (h : X) : Continuous (delta F h) := by unfold delta; fun_prop

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] in
theorem tc (a : ℝ) (h : X) : Continuous (toll Ω a h) :=
  (wc Ω).add (((wc Ω).comp (continuous_const.mul continuous_id)).const_mul _)

omit [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] in
include op in
theorem tp {a : ℝ} (ha : 0 < a) (h x : X) : 0 < toll Ω a h x :=
  add_pos (wpos Ω x (op x)) (mul_pos ha (wpos Ω _ (op _)))

omit [SecondCountableTopology X] [T2Space X] in
include op in
theorem response_price (F : C(X,ℂ)) {a : ℝ} (ha : 0 < a) (h : X)
    (unit : (∫ x, weight Ω x ∂ν) = 1) :
    mean ν Ω F h ^2 ≤ reply ν Ω F h a * (1+a) := by
  have c := (dc F h).mul (wc Ω)
  have ct := tc Ω a h
  have te : (∫ x, toll Ω a h x ∂ν) = 1+a := by
    unfold toll
    have vh : Integrable (fun x => a*weight Ω (h⁻¹*x)) ν := int ν (((wc Ω).comp
      (continuous_const.mul continuous_id)).const_mul a)
    rw [integral_add (int ν (wc Ω)) vh,integral_const_mul,
      integral_mul_left_eq_self (weight Ω) h⁻¹,unit,mul_one]
  let u := mean ν Ω F h / (1+a)
  have it := (int ν c).const_mul (2*u)
  have igr : Integrable (fun x => (delta F h x * weight Ω x)^2/toll Ω a h x) ν := int ν ((c.pow 2).div ct fun x => (tp Ω op ha h x).ne')
  have eq : (∫ x, 2*u*(delta F h x * weight Ω x) ∂ν) ≤
      ∫ x, ((delta F h x * weight Ω x)^2/toll Ω a h x + u^2*toll Ω a h x) ∂ν := by
    refine integral_mono it (igr.add ((int ν ct).const_mul (u^2))) fun x => ?_
    let v := delta F h x * weight Ω x
    change 2*u*v ≤ v^2 / toll Ω a h x + u^2*toll Ω a h x
    have ht := tp Ω op ha h x
    field_simp
    linarith only [sq_nonneg (v-u*toll Ω a h x)]
  rw [integral_const_mul,integral_add igr ((int ν ct).const_mul (u^2)),
    integral_const_mul,te] at eq
  change 2*u*mean ν Ω F h ≤ reply ν Ω F h a + u^2*(1+a) at eq
  unfold u at eq
  field_simp at eq
  linarith only [eq]

include kp op rp row in
theorem compare (F : C(X,ℂ)) {a : ℝ} (ha : 0 < a) (h : X)
    (turns : ∀ x y, (K x y).re^2 ≤ a*(K (h*x) y).re*(K (h⁻¹*x) y).re) :
    reply ν Ω F h a ≤ (1+a)*motion ν K Ω r F := by
  have c := int ν (rc ν K Ω (r:=r) F)
  have d : Integrable (fun x => rowLoss ν K Ω r F (h*x)) ν := int ν ((rc ν K Ω (r:=r) F).comp (continuous_const.mul continuous_id))
  unfold motion
  rw [add_mul,one_mul]
  conv_rhs => rhs;rhs;rw [← integral_mul_left_eq_self _ h]
  rw [← integral_const_mul,← integral_add c (d.const_mul a)]
  have igr := int ν ((((dc F h).mul (wc Ω)).pow 2).div (tc Ω a h)
    fun x => (tp Ω op ha h x).ne')
  apply integral_mono igr
  · exact c.add (d.const_mul a)
  intro x
  let v := delta F h x * weight Ω x
  have hv : 0 ≤ v := mul_nonneg (norm_nonneg _) (wpos _ _ (op x)).le
  have ht := tp Ω op ha h x
  have b := row_price ν K Ω kp op rp row ha (turns x) F (v/toll Ω a h x)
    (div_nonneg hv ht.le)
  let s := rowLoss ν K Ω r F x + a*rowLoss ν K Ω r F (h*x)
  have e : 2*(v/toll Ω a h x)*v ≤ (v/toll Ω a h x)^2*toll Ω a h x+s := by
    unfold v at *
    rw [← mul_assoc];exact b
  change v^2 / toll Ω a h x ≤ s
  field_simp at e ⊢
  linarith only [e]

#print axioms wc
#print axioms dc
#print axioms tc
#print axioms tp
#print axioms response_price
#print axioms compare
end BothTurns
