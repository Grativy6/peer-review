import Schedule
/-! Round the imported pressure constant upward without floating-point arithmetic. -/
open Real YM.Wilson.TorusProbe
noncomputable section
namespace SixRoutes

theorem exp_lower : 27/10 ≤ exp 1 := by
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100+1)
    (Real.add_one_le_exp (1/100)) 100
  rw [← exp_nat_mul,show ((100:ℕ):ℝ)*(1/100) = 1 by norm_num] at b
  exact (by norm_num : (27:ℝ)/10 ≤ (1/100+1)^100).trans b

theorem shell_bound (j : ℕ) :
    shellTerm 8 j ≤ ((27:ℝ)^8 * exp (-7)) * (9/10)^j := by
  have h : (3:ℝ)*j ≤ 27 * exp ((j:ℝ)/9-1) := by
    linarith only [Real.add_one_le_exp ((j:ℝ)/9-1)]
  have e : exp (-(1/9:ℝ)) ≤ 9/10 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [Real.add_one_le_exp (1/9)]
  unfold shellTerm
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 8)
    (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le e j)
    (by positivity : 0 ≤ (27:ℝ)^8 * exp (-7)))
  rw [mul_pow,← exp_nat_mul,← exp_nat_mul,mul_left_comm,← exp_add,mul_assoc,← exp_add]
  right
  congr 2
  push_cast
  ring

theorem shell_le : shellConstant 8 ≤ 124 := by
  have lo : (0:ℝ) ≤ 9/10 := by norm_num
  have hi : (9:ℝ)/10 < 1 := by norm_num
  have h := Summable.tsum_le_tsum shell_bound (shellTerm_summable 8)
    ((summable_geometric_of_lt_one lo hi).mul_left _)
  rw [tsum_mul_left,tsum_geometric_of_lt_one lo hi] at h
  have p : 10*(27:ℝ)^8 * exp (-7) ≤ 9/10 * exp 22 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_assoc,← exp_add]
    have q := pow_le_pow_left₀ (by norm_num) exp_lower 29
    rw [← exp_nat_mul,show ((29:ℕ):ℝ)*1=22+7 by norm_num] at q
    linarith only [q]
  have s : shellSum 8 ≤ exp 22 := by
    unfold shellSum
    norm_num at h
    linarith only [h,p,Real.add_one_le_exp 22]
  have up := (Real.log_le_iff_le_exp (zero_lt_one.trans_le (shellSum_ge_one 8))).mpr s
  unfold shellConstant
  linarith

theorem clean_price (n : ℕ) :
    (n:ℝ)/60000 - 1/n ≤ priceLine n := by
  have h := shellConstant_pos 8
  unfold priceLine
  exact sub_le_sub (div_le_div_of_nonneg_left (Nat.cast_nonneg n)
    (by positivity : 0 < 480 * shellConstant 8) (by linarith only [shell_le])) le_rfl

theorem clean_edge (n : ℕ) : edgeLine n ≤ 120000/(n:ℝ) :=
  div_le_div_of_nonneg_right (by linarith only [shell_le]) (Nat.cast_nonneg _)

#print axioms exp_lower
#print axioms shell_bound
#print axioms shell_le
#print axioms clean_price
#print axioms clean_edge
end SixRoutes

