import TurningCost
import GroundBalance

open MeasureTheory YM.Wilson
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace BothTurns
set_option maxHeartbeats 1200000
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

theorem int {f : X → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem weighted {p g s : ℝ} (hp : 0 < p) (b : g^2 ≤ p*s) (u v : ℝ) :
    2*u*g*v ≤ v^2*p + u^2*s := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [sq_nonneg (v*p-u*g),mul_le_mul_of_nonneg_left b (sq_nonneg u)]

theorem integrate_sq {f g r : X → ℝ} (cf : Continuous f) (cg : Continuous g)
    (cr : Continuous r) (pos : ∀ x, 0 < f x) (p : 0 < ∫ x, r x ∂ν)
    (le : ∀ x, g x ^2 ≤ f x * r x) :
    (∫ x, g x ∂ν)^2 ≤ (∫ x, f x ∂ν) * (∫ x, r x ∂ν) := by
  let t := (∫ x, g x ∂ν)/(∫ x, r x ∂ν)
  have h := integral_mono ((int ν cg).const_mul (2*t))
    ((int ν cf).add ((int ν cr).const_mul (t^2))) (fun x => by
      change 2*t*g x ≤ f x + t^2*r x
      simpa only [mul_one,one_pow,one_mul] using weighted (pos x) (le x) t 1)
  change (∫ x, 2*t*g x ∂ν) ≤ ∫ x, (f x + t^2*r x) ∂ν at h
  rw [integral_add (int ν cf) ((int ν cr).const_mul (t^2)),integral_const_mul,
    integral_const_mul] at h
  unfold t at h
  field_simp at h
  linarith only [h]

variable (K : C(X,C(X,ℂ))) (Ω : C(X,ℂ)) {r : ℝ}
    (kp : ∀ x y, 0 < K x y) (op : ∀ x, 0 < Ω x) (rp : 0 < r)
    (row : ∀ x, (∫ y, (K x y).re*(Ω y).re ∂ν) = r*(Ω x).re)

def weight (x : X) := (Ω x).re^2
def joint (r : ℝ) (x y : X) := (Ω x).re * ((K x y).re*(Ω y).re) / r

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem wpos (x : X) (h : 0 < Ω x) : 0 < weight Ω x :=
  pow_pos (Complex.pos_iff.mp h).1 _

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
include kp op rp in
theorem jpos (x y : X) : 0 < joint K Ω r x y :=
  div_pos (mul_pos (Complex.pos_iff.mp (op x)).1 (mul_pos
    (Complex.pos_iff.mp (kp _ _)).1 (Complex.pos_iff.mp (op y)).1)) rp

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure ν] in
include row rp in
theorem marginal (x : X) : (∫ y, joint K Ω r x y ∂ν) = weight Ω x := by
  unfold joint weight
  rw [integral_div,integral_const_mul,row]
  field_simp

include kp op rp row in
theorem vacuum {x p m : X} {a : ℝ} (ha : 0 < a)
    (turns : ∀ y, (K x y).re^2 ≤ a*(K p y).re*(K m y).re) :
    (Ω x).re^2 ≤ a*(Ω p).re*(Ω m).re := by
  have ct (v : X) : Continuous (fun y => (K v y).re*(Ω y).re) :=
    (Complex.continuous_re.comp (K v).continuous).mul (Complex.continuous_re.comp Ω.continuous)
  have b := integrate_sq ν (ct p) (ct x) ((ct m).const_mul a)
    (fun y => mul_pos (Complex.pos_iff.mp (kp _ _)).1 (Complex.pos_iff.mp (op _)).1)
    (by rw [integral_const_mul,row];exact mul_pos ha (mul_pos rp (Complex.pos_iff.mp (op m)).1))
    (fun y => by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (turns y) (sq_nonneg _)).trans_eq (by ring))
  rw [integral_const_mul,row,row,row] at b
  apply le_of_mul_le_mul_left _ (pow_pos rp 2)
  linarith only [b]

include kp op rp row in
theorem joint_bend {x p m : X} {a : ℝ} (ha : 0 < a)
    (turns : ∀ y, (K x y).re^2 ≤ a*(K p y).re*(K m y).re) (y : X) :
    joint K Ω r x y ^ 2 ≤ joint K Ω r p y * (a^2 * joint K Ω r m y) := by
  have v := vacuum ν K Ω kp op rp row ha turns
  have h := mul_le_mul v (turns y) (sq_nonneg _)
    (le_trans (sq_nonneg _) v)
  unfold joint
  rw [div_pow,mul_pow,mul_pow]
  rw [← mul_assoc]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg (Ω y).re))
    (sq_nonneg r)).trans_eq (by ring)

#print axioms int
#print axioms weighted
#print axioms integrate_sq
#print axioms wpos
#print axioms jpos
#print axioms marginal
#print axioms vacuum
#print axioms joint_bend
end BothTurns
