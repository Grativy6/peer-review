import Cut

/-! Scalar part of the three-time test. V = initial squared lead.
D = single-signal lag-one covariance, B = lag-two covariance.
H = weighted product of the leads with a strict middle check.
All amounts include the common normalization before division by V. -/
namespace Difference

theorem middle (V D B G H U : ℝ)
    (hv : 0 < V) (d0 : 0 ≤ D) (start : D ≤ G)
    (cs : G^2 ≤ V*H) (forget : H ≤ U) (finish : 2*U ≤ V+B) :
    (D/V)^2 ≤ H/V ∧ H/V ≤ (1+B/V)/2 := by
  constructor
  · rw [div_pow, div_le_div_iff₀ (by positivity) hv]
    have h := (pow_le_pow_left₀ d0 start 2).trans cs
    linarith only [mul_le_mul_of_nonneg_right h hv.le]
  · rw [div_le_iff₀ hv]
    rw [div_mul_eq_mul_div, add_mul, div_mul_cancel₀ _ hv.ne']
    linarith

theorem pass_back (r h q b : ℝ) (lo : r^2 ≤ h) (test : h ≤ q)
    (cap : q ≤ b^2) (p : 0 ≤ b) : r ≤ b := by
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < r+b by linarith)]

theorem pass_forward (r h b : ℝ) (hi : h ≤ (1+r)/2) (cap : r ≤ b^2) :
    h ≤ (1+b^2)/2 := by linarith

#print axioms middle
#print axioms pass_back
#print axioms pass_forward
end Difference
