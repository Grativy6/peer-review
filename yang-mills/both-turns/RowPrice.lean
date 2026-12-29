import VacuumBend

open MeasureTheory YM.Wilson
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace BothTurns
set_option maxHeartbeats 1200000
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

theorem split {q p m a t : ℝ} (pos : 0 < q) (pos' : 0 < p)
    (ha : 0 < a) (ht : 0 ≤ t) (b : q^2 ≤ p*(a^2*m)) (x y z : ℂ) :
    2*t*‖y-x‖*q ≤ t^2*(q+a*m) + (q*‖x-z‖^2 + a*(p*‖y-z‖^2)) := by
  have h := weighted (mul_pos ha pos') (g:=q) (s:=a*m) (b.trans_eq (by ring)) t ‖y-z‖
  have u := weighted pos (g:=q) (s:=q) (sq q).le t ‖x-z‖
  have e : ‖y-x‖ ≤ ‖y-z‖ + ‖x-z‖ := by
    rw [← sub_sub_sub_cancel_right y x z]
    exact norm_sub_le _ _
  linarith only [h,u,mul_le_mul_of_nonneg_left e (mul_nonneg ht pos.le)]

variable (K : C(X,C(X,ℂ))) (Ω : C(X,ℂ)) {r : ℝ}
    (kp : ∀ x y, 0 < K x y) (op : ∀ x, 0 < Ω x) (rp : 0 < r)
    (row : ∀ x, (∫ y, (K x y).re*(Ω y).re ∂ν) = r*(Ω x).re)

def rowLoss (r : ℝ) (F : C(X,ℂ)) (x : X) :=
   ∫ y, joint K Ω r x y * ‖F x-F y‖^2 ∂ν
def motion (r : ℝ) (F : C(X,ℂ)) := ∫ x, rowLoss ν K Ω r F x ∂ν

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem jc (x : X) : Continuous (joint K Ω r x) := by
  unfold joint
  fun_prop

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem jcc [LocallyCompactSpace X] : Continuous (fun w : X × X => joint K Ω r w.1 w.2) := by
  have hc : Continuous (fun w : X × X => K w.1 w.2) :=
    (K.continuous.comp continuous_fst).eval continuous_snd
  unfold joint
  fun_prop

theorem ri (F : C(X,ℂ)) (x : X) :
    Integrable (fun y => joint K Ω r x y * ‖F x-F y‖^2) ν :=
  int ν ((jc K Ω x).mul ((continuous_const.sub F.continuous).norm.pow 2))

variable [SecondCountableTopology X]
theorem rc [LocallyCompactSpace X] (F : C(X,ℂ)) :
    Continuous (rowLoss ν K Ω r F) := by
  have e : Continuous (Function.uncurry (fun x y => joint K Ω r x y * ‖F x-F y‖^2)) :=
    (jcc K Ω).mul (((F.continuous.comp continuous_fst).sub
      (F.continuous.comp continuous_snd)).norm.pow 2)
  unfold rowLoss
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ:=ν) e isCompact_univ

omit [SecondCountableTopology X] in
include kp op rp row in
theorem row_price {x p m : X} {a : ℝ} (ha : 0 < a)
    (turns : ∀ y, (K x y).re^2 ≤ a*(K p y).re*(K m y).re)
    (F : C(X,ℂ)) (t : ℝ) (ht : 0 ≤ t) :
    2*t*‖F p-F x‖*weight Ω x ≤ t^2*(weight Ω x + a*weight Ω m) +
      (rowLoss ν K Ω r F x + a*rowLoss ν K Ω r F p) := by
  have c (v) := int ν (jc K Ω (r:=r) v)
  have u : Integrable (fun y => joint K Ω r x y + a*joint K Ω r m y) ν := (c x).add ((c m).const_mul a)
  have v : Integrable (fun y => joint K Ω r x y * ‖F x-F y‖^2+a*(joint K Ω r p y * ‖F p-F y‖^2)) ν := (ri ν K Ω (r:=r) F x).add ((ri ν K Ω (r:=r) F p).const_mul a)
  have b : (∫ y, 2*t*‖F p-F x‖*joint K Ω r x y ∂ν) ≤
      ∫ y, t^2*(joint K Ω r x y+a*joint K Ω r m y) +
        (joint K Ω r x y * ‖F x-F y‖^2+a*(joint K Ω r p y * ‖F p-F y‖^2)) ∂ν :=
    integral_mono ((c x).const_mul _) ((u.const_mul _).add v) fun y =>
      split (jpos K Ω kp op rp x y) (jpos K Ω kp op rp p y) ha ht
        (joint_bend ν K Ω kp op rp row ha turns y) (F x) (F p) (F y)
  rw [integral_const_mul,integral_add (u.const_mul _) v,integral_const_mul,
    integral_add (c x) ((c m).const_mul a),
    integral_add (ri ν K Ω F x) ((ri ν K Ω F p).const_mul a),
    integral_const_mul,integral_const_mul,marginal ν K Ω rp row,marginal ν K Ω rp row] at b
  exact b

#print axioms split
#print axioms jc
#print axioms jcc
#print axioms ri
#print axioms rc
#print axioms row_price
end BothTurns
