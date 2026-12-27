import LocalTaylor

noncomputable section
namespace TraceWindow

def quad (g : ℝ → ℝ) (a z : ℝ) :=
  g a - iteratedDeriv 1 g a*z + (iteratedDeriv 1 g a+iteratedDeriv 2 g a)*z^2/2

theorem quadratic_error (g : ℝ → ℝ) (s : ContDiff ℝ 3 g)
    {a z B d : ℝ} (hB : 1 ≤ B) (small : d ≤ 1/2) (hz : |z| ≤ d)
    (one : |iteratedDeriv 1 g a| ≤ |g a| * B)
    (two : |iteratedDeriv 2 g a| ≤ |g a| * B^2)
    (three : ∀ x, |x-a| ≤ 2*d → |iteratedDeriv 3 g x| ≤ |g a| * B^3) :
    |g (a+shift z)-quad g a z| ≤ 7 * |g a| * (B*d)^3 := by
  have d0 := (abs_nonneg z).trans hz
  have b0 : 0 ≤ B := by linarith
  obtain ⟨l,m,r⟩ := log_errors small hz
  have tay := local_taylor g s a (shift z) (C:=|g a| * B^3) fun x h => three x (h.trans l)
  have sq : |(shift z)^2-z^2| ≤ 6*d^3 := by
    have lm : |shift z-z| ≤ 3*d := by
      linarith [show |shift z-z| ≤ |shift z| + |z| from abs_sub _ _]
    rw [sq_sub_sq,abs_mul]
    apply (mul_le_mul m lm (abs_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  have u : |iteratedDeriv 1 g a * (shift z+z-z^2/2)| ≤ 2 * |g a| * (B*d)^3 := by
    rw [abs_mul]
    apply (mul_le_mul one r (abs_nonneg _) (by positivity)).trans
    have q := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (show 1 ≤ 3 by decide))
      (by positivity : 0 ≤ 2 * |g a| * d^3)
    linarith
  have v : |iteratedDeriv 2 g a * ((shift z)^2-z^2)| ≤ 6 * |g a| * (B*d)^3 := by
    rw [abs_mul]
    apply (mul_le_mul two sq (abs_nonneg _) (by positivity)).trans
    have q := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (show 2 ≤ 3 by decide))
      (by positivity : 0 ≤ 6 * |g a| * d^3)
    linarith
  have w := tay.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) l 3) (by positivity))
    (by norm_num))
  unfold quad
  rw [abs_le]
  have nn : 0 ≤ |g a| * B^3*d^3 := by positivity
  constructor <;> linarith only [abs_le.mp u,abs_le.mp v,abs_le.mp w,nn]

theorem derivatives (f : ℝ → ℝ) (j i : ℕ) :
    iteratedDeriv (j+i) f = iteratedDeriv i (iteratedDeriv j f) := by
  rw [Nat.add_comm,iteratedDeriv_eq_iterate, Function.iterate_add_apply,
    iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate]

theorem selected_error (f : ℝ → ℝ) {a B d : ℝ} {j : ℕ}
    (s : ContDiff ℝ 3 (iteratedDeriv j f)) (hB : 1 ≤ B) (small : d ≤ 1/2)
    (sel : Selected (fun i => iteratedDeriv i f) B (2*d) 3 j a)
    (d0 : 0 ≤ d) {W : ℝ} (hw : |W| ≤ 1) :
    let g := iteratedDeriv j f
    |g (a+shift (d*W))-quad g a (d*W)| ≤ 7 * |g a| * (B*d)^3 := by
  apply quadratic_error _ s hB small
  · rw [abs_mul,abs_of_nonneg d0]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw d0
  · have v := sel.2.2 1 le_rfl (by decide) 0 (by rw [abs_zero];positivity)
    simp only [derivatives f j 1,add_zero,pow_one,Real.norm_eq_abs] at v
    exact v
  · have v := sel.2.2 2 (by decide) (by decide) 0 (by rw [abs_zero];positivity)
    simp only [derivatives f j 2,add_zero,Real.norm_eq_abs] at v
    exact v
  · intro x h
    have v := sel.2.2 3 (by decide) le_rfl (x-a) h
    simp only [derivatives f j 3,add_sub_cancel,Real.norm_eq_abs] at v
    exact v

#print axioms log_errors
#print axioms local_taylor
#print axioms quadratic_error
#print axioms derivatives
#print axioms selected_error
end TraceWindow
