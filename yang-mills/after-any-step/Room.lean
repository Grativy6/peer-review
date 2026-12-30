import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace AfterStep
theorem collect {R lam E S C t Q J : ℝ} (hr : 1 ≤ R) (_hl : 0 < lam) (_he : 0 ≤ E)
    (hs : lam * E ≤ S) (hc : t*S ≤ C) (ht : 0 ≤ t) (hq : Q ≤ R*S)
    (hj : 2*(t/R)*C - (t/R)^2 * Q ≤ J) :
    t^2/R * lam * E ≤ J := by
  have rp : 0 < R := by linarith
  have tr : 0 ≤ t/R := by positivity
  apply le_trans _ hj
  calc
    _ ≤ t^2/R * S := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2*(t/R)*(t*S) - (t/R)^2 * (R*S) := by field_simp; ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hc (by positivity))
      (mul_le_mul_of_nonneg_left hq (sq_nonneg _))

theorem peak_cap {p x y z : ℝ} (hp : 0 < p) (hx : 0 < x) (hy : y ≤ x)
    (hz : 0 < z) (bound : x^2 ≤ p*y*z) : x^2 ≤ p^2*z^2 := by
  have le : x ≤ p*z := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [bound,mul_le_mul_of_nonneg_right hy (mul_pos hp hz).le]
  rw [← mul_pow]
  exact pow_le_pow_left₀ hx.le le 2

theorem shift_price {e R w z : ℝ} (he : 0 ≤ e) (hr : 1 ≤ R) (hw : 0 ≤ w)
    (hz : z ≤ R*w) : w + e*z ≤ (1+e)*R*w := by
  linarith only [mul_le_mul_of_nonneg_left hz he,mul_le_mul_of_nonneg_right hr hw]

theorem cancellation {R S D E J t : ℝ} (rp : 0 < R) (ep : 0 < E) (le : E ≤ S)
    (bound : (D-S)^2 ≤ R*S*J) (low : J < t^2/R*E) (ht : 0 ≤ t) :
    |D/S-1| < t := by
  have sp := ep.trans_le le
  rw [div_sub_one sp.ne',abs_div,abs_of_pos sp,div_lt_iff₀ sp]
  have step := low.trans_le (mul_le_mul_of_nonneg_left le (div_nonneg (sq_nonneg t) rp.le))
  rw [div_mul_eq_mul_div,lt_div_iff₀ rp] at step
  apply lt_of_pow_lt_pow_left₀ 2 (mul_nonneg ht sp.le)
  rw [sq_abs,mul_pow]
  linarith only [bound,mul_lt_mul_of_pos_right step sp]

#print axioms cancellation
#print axioms collect
#print axioms peak_cap
#print axioms shift_price
end AfterStep
