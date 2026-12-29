import TotalVariance
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A link law need not be central. The overlap is only required at one
short root of each desired translation. Haar variance and that link's
own variance are different quantities.
-/
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace HaarStep

theorem pair {p a b u v d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (op : p ≤ 2*√a*√b) (hd : 0 ≤ d) (tri : d ≤ u+v) :
    d^2*p ≤ 4*(a*u^2+b*v^2)+(d^2/4)*(a+b) := by
  have r := mul_le_mul_of_nonneg_left tri
    (show 0 ≤ 2*√a*√b*d by positivity)
  have t := mul_le_mul_of_nonneg_left op (sq_nonneg d)
  have j := sq_nonneg (2*√a*u-√b*d/2)
  have k := sq_nonneg (2*√b*v-√a*d/2)
  linarith only [r,t,j,k,congrArg (fun z : ℝ => z*(4*u^2+d^2/4)) (sq_sqrt ha),
    congrArg (fun z : ℝ => z*(4*v^2+d^2/4)) (sq_sqrt hb)]

theorem log_overlap {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (log_budget : 2*log p - 1 ≤ log a + log b) :
    p ≤ 2*√a*√b := by
  have lower := Real.exp_le_exp.mpr (show log p + (-1/2) ≤ log (√a)+log (√b) by
    rw [Real.log_sqrt ha.le,Real.log_sqrt hb.le];linarith)
  rw [exp_add,exp_add,exp_log hp,exp_log (sqrt_pos.mpr ha),exp_log (sqrt_pos.mpr hb)] at lower
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-1/2)) hp.le
  linarith only [lower,e]

variable {G V : Type*} [Group G] [NormedAddCommGroup V]
  (F : G → V) (m : V)
  (shift : ∀ x y z, ‖F (x*y)-F (x*z)‖ = ‖F y - F z‖)

include shift in
theorem short (p : G → ℝ) (pos : ∀ x, 0 ≤ p x)
    (h : G) (over : ∀ x, p x ≤ 2*√(p (x*h))*√(p (x*h⁻¹))) (x : G) :
    let d := ‖F (h^2)-F 1‖
    d^2*p x ≤ 4*(p (x*h)*‖F (x*h)-m‖^2 + p (x*h⁻¹)*‖F (x*h⁻¹)-m‖^2)
      + d^2/4*(p (x*h)+p (x*h⁻¹)) := by
  apply pair (pos _) (pos _) (over x) (norm_nonneg _)
  have eq := shift (x*h⁻¹) (h^2) 1
  rw [pow_two,mul_assoc x,inv_mul_cancel_left,mul_one] at eq
  rw [pow_two,← eq]
  simpa only [norm_sub_rev m] using norm_sub_le_norm_sub_add_norm_sub (F (x*h)) m (F (x*h⁻¹))

include shift in
theorem chain (h : G) (n : ℕ) :
    ‖F ((h^2)^n)-F 1‖ ≤ n*‖F (h^2)-F 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have d := shift ((h^2)^n) (h^2) 1
    rw [mul_one] at d
    rw [pow_succ,Nat.cast_succ]
    apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (F ((h^2)^n)) _)
    linarith only [d,ih]

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
  [Measure.IsMulRightInvariant ν]

include shift in
theorem average_short (cf : Continuous F) (p : G → ℝ) (cp : Continuous p)
    (pos : ∀ x, 0 ≤ p x) (unit : (∫ x, p x ∂ν)=1)
    (h : G) (over : ∀ x, p x ≤ 2*√(p (x*h))*√(p (x*h⁻¹))) :
    ‖F (h^2)-F 1‖^2 ≤ 16 * ∫ x, p x * ‖F x - m‖^2 ∂ν := by
  let d := ‖F (h^2)-F 1‖
  let A := fun x => p x * ‖F x-m‖^2
  have ca : Continuous A := by unfold A;fun_prop
  have ok (b : G → ℝ) (hc : Continuous b) : Integrable b ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have z : (∫ x, d^2*p x ∂ν) ≤ ∫ x, 4*(A (x*h)+A (x*h⁻¹))+
      d^2/4*(p (x*h)+p (x*h⁻¹)) ∂ν :=
    integral_mono (ok _ (by fun_prop)) (ok _ (by fun_prop))
      (short F m shift p pos h over)
  rw [integral_const_mul,unit,integral_add (ok _ (by fun_prop)) (ok _ (by fun_prop)),
    integral_const_mul, integral_const_mul,
    integral_add (ok _ (by fun_prop)) (ok _ (by fun_prop)),
    integral_add (ok _ (by fun_prop)) (ok _ (by fun_prop)),
    integral_mul_right_eq_self A h,integral_mul_right_eq_self A h⁻¹,
    integral_mul_right_eq_self p h,integral_mul_right_eq_self p h⁻¹,unit] at z
  change d^2 ≤ 16 * ∫ x, A x ∂ν
  linarith only [z]

include shift in
theorem orbit_price (cf : Continuous F) (p : G → ℝ) (cp : Continuous p)
    (pos : ∀ x, 0 ≤ p x) (unit : (∫ x, p x ∂ν)=1) (n : ℕ)
    (root : ∀ g : G, ∃ h : G, (h^2)^n=g ∧
      ∀ x, p x ≤ 2*√(p (x*h))*√(p (x*h⁻¹))) :
    (∫ g, ‖F g-F 1‖^2 ∂ν) ≤ 16*(n:ℝ)^2*(∫ x, p x*‖F x-m‖^2 ∂ν) := by
  have ok : Integrable (fun g => ‖F g-F 1‖^2) ν :=
    (show Continuous (fun g => ‖F g-F 1‖^2) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply le_trans (b := ∫ _g : G, 16*(n:ℝ)^2*(∫ x, p x*‖F x-m‖^2 ∂ν) ∂ν)
  · apply integral_mono ok (integrable_const _)
    intro g
    obtain ⟨h,r,hp⟩ := root g
    rw [← r]
    have u := pow_le_pow_left₀ (norm_nonneg _) (chain F shift h n) 2
    rw [mul_pow] at u
    linarith only [u,mul_le_mul_of_nonneg_left
      (average_short F m shift ν cf p cp pos unit h hp) (sq_nonneg (n:ℝ))]
  · simp

#print axioms orbit_price
#print axioms pair
#print axioms log_overlap
#print axioms short
#print axioms chain
#print axioms average_short
end HaarStep

