import Endpoint

/-! A boundary case for uniform approximation on the full real chart.
There is no assertion that this shape is a large admissible prime trace. -/
noncomputable section
namespace TraceWindow

def shape (d w : ℝ) := 1 / (1+d*w)

theorem second {d : ℝ} (hd : 0 < d) (small : d < 1) :
    shape d (-1) - 2*shape d 0 + shape d 1 = 2*d^2/(1-d^2) := by
  have l : 0 < 1-d := by linarith
  have r : 0 < 1+d := by linarith
  have s : 0 < 1-d^2 := by nlinarith
  unfold shape
  rw [mul_neg_one,← sub_eq_add_neg,mul_zero,add_zero,mul_one]
  field_simp
  ring

theorem affine_floor {d E a b : ℝ} (hd : 0 < d) (small : d < 1)
    (err : ∀ w : ℝ, |w| ≤ 1 → |shape d w - (a+b*w)| ≤ E) :
    d^2/(2*(1-d^2)) ≤ E := by
  have l := abs_le.mp (err (-1) (by norm_num))
  have m := abs_le.mp (err 0 (by norm_num))
  have r := abs_le.mp (err 1 (by norm_num))
  have k : 0 < 1-d^2 := by nlinarith
  have f : 4*(d^2/(2*(1-d^2))) = 2*d^2/(1-d^2) := by field_simp;ring
  linarith [second hd small]

theorem unit_floor {d E b : ℝ} (hd : 0 < d) (small : d < 1)
    (err : ∀ w : ℝ, |w| ≤ 1 → |shape d w - (1+b*w)| ≤ E) :
    d^2/(1-d^2) ≤ E := by
  have l := abs_le.mp (err (-1) (by norm_num))
  have r := abs_le.mp (err 1 (by norm_num))
  have m : shape d 0 = 1 := by simp [shape]
  have f : 2*(d^2/(1-d^2)) = 2*d^2/(1-d^2) := by ring
  linarith [second hd small]

theorem unit_attained {d w : ℝ} (hd : 0 < d) (small : d < 1) (hw : |w| ≤ 1) :
    |shape d w - (1+(-d/(1-d^2))*w)| ≤ d^2/(1-d^2) := by
  have z : 0 < 1+d*w := by nlinarith [(abs_le.mp hw).1]
  have k : 0 < 1-d^2 := by nlinarith
  have lo : 0 ≤ 1-w^2 := by nlinarith [abs_le.mp hw]
  have up : 0 ≤ 1+w^2 + 2*d*w := by nlinarith [sq_nonneg (d+w)]
  rw [abs_le]
  unfold shape
  constructor <;> field_simp
  · linarith [mul_nonneg (sq_nonneg d) up]
  · linarith [mul_nonneg (sq_nonneg d) lo]

theorem quadratic_shape {d w : ℝ} (hd : 0 < d) (small : d ≤ 1/2) (hw : |w| ≤ 1) :
    |shape d w - (1-d*w+d^2*w^2)| ≤ 2*d^3 := by
  have z : 1/2 ≤ 1+d*w := by nlinarith [(abs_le.mp hw).1]
  have p : 0 < 1+d*w := by linarith
  have id : shape d w - (1-d*w+d^2*w^2) = -(d*w)^3/(1+d*w) := by
    unfold shape
    field_simp;ring
  rw [id,abs_div,abs_neg,abs_pow,abs_mul,abs_of_pos hd,abs_of_pos p,div_le_iff₀ p]
  have h := pow_le_pow_left₀ (abs_nonneg (d* w)) (by
    rw [abs_mul,abs_of_pos hd];exact mul_le_of_le_one_right hd.le hw : |d*w| ≤ d) 3
  rw [abs_mul,abs_of_pos hd] at h
  linarith [mul_le_mul_of_nonneg_left z (show 0 ≤ d^3 by positivity)]

#print axioms affine_floor
#print axioms unit_floor
#print axioms unit_attained
#print axioms quadratic_shape
end TraceWindow
