import Quadratic

/-! A real analytic reduction for the whole-word, single-response case.
No estimate about primes is assumed here. -/
noncomputable section
namespace TraceWindow

def Smooth (f : ℝ → ℝ) := ∀ n : ℕ, ContDiff ℝ n f

theorem smooth_deriv {f : ℝ → ℝ} (h : Smooth f) (j : ℕ) :
    Smooth (iteratedDeriv j f) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    intro n
    rw [iteratedDeriv_succ]
    have hs := ih (n+1)
    rw [Nat.cast_add,Nat.cast_one] at hs
    exact hs.deriv'

theorem smooth_row {f : ℝ → ℝ} (h : Smooth f) {B d C : ℝ} {J : ℕ}
    (b : 1 ≤ B) (pos : 0 ≤ d) (small : d ≤ 1/2) (bd : B*d ≤ 1)
    (init : 0 < |f 0|) (cut : C < |f 0| * B^(J+1))
    (cap : ∀ j : ℕ, j ≤ J+3 → ∀ a ∈ Window (2*d) j, |iteratedDeriv j f a| ≤ C) :
    ∃ j ≤ J, ∃ a ∈ Window (2*d) j,
      |f 0| * B^j ≤ |iteratedDeriv j f a| ∧
      ∃ c₁ c₂ : ℝ, |c₁| ≤ 1 ∧ |c₂| ≤ 1 ∧
      ∀ W : ℝ, |W| ≤ 1 →
        |iteratedDeriv j f (a + shift (d*W)) / iteratedDeriv j f a -
          (1 + c₁*W + c₂*W^2)| ≤ 7*(B*d)^3 := by
  let F (i : ℕ) := iteratedDeriv i f
  have cont (i : ℕ) : Continuous (F i) := (smooth_deriv h i 0).continuous
  have b0 : 0 < B := by linarith
  have tail := tail_from_cap (F:=F) (J:=J) (m:=3) (R:=2*d) (C:=C) b
    (by simpa [F] using cut) (by simpa [F] using cap)
  obtain ⟨j,hj,a,sel⟩ := select_row F J 3 b0 (by positivity) cont tail
  let g := F j
  have low : |f 0| * B^j ≤ |g a| := by simpa [g,F] using sel.2.1
  have ga := lt_of_lt_of_le (mul_pos init (pow_pos b0 j)) low
  have ne := abs_pos.mp ga
  let u := iteratedDeriv 1 g a
  let v := iteratedDeriv 2 g a
  have hu : |u| ≤ |g a| * B := by
    have hh := sel.2.2 1 (by decide) (by decide) 0 (by rw [abs_zero];positivity)
    simpa only [g,u,F,derivatives f j 1,Real.norm_eq_abs,add_zero,pow_one] using hh
  have hv : |v| ≤ |g a| * B^2 := by
    have hh := sel.2.2 2 (by decide) (by decide) 0 (by rw [abs_zero];positivity)
    simpa only [g,v,F,derivatives f j 2,Real.norm_eq_abs,add_zero] using hh
  refine ⟨j,hj,a,sel.1,low,(-u*d)/(g a),(u+v)*d^2/(2*g a),?_,?_,?_⟩
  · rw [abs_div,abs_mul,abs_neg,abs_of_nonneg pos,div_le_iff₀ ga]
    linarith [mul_le_mul_of_nonneg_right hu pos,
      mul_le_mul_of_nonneg_left bd ga.le]
  · rw [abs_div,abs_mul,abs_pow,abs_of_nonneg pos,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      div_le_iff₀ (by positivity)]
    have sum : |u+v| ≤ 2 * |g a| * B^2 := by
      have s := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b (show 1 ≤ 2 by decide)) ga.le
      linarith [abs_add_le u v]
    have k := pow_le_pow_left₀ (by positivity) bd 2
    linarith [mul_le_mul_of_nonneg_right sum (sq_nonneg d),
      mul_le_mul_of_nonneg_left k ga.le]
  · intro W hw
    have he : 1+(-u*d)/(g a)*W + (u+v)*d^2/(2*g a)*W^2 = quad g a (d*W)/(g a) := by
      unfold quad
      change 1 + -u*d / g a * W + (u+v)*d^2 / (2*g a) * W^2 =
        (g a-u*(d*W)+(u+v)*(d*W)^2/2) / g a
      field_simp
      ring
    change |g _ / g a - _| ≤ _
    rw [he,← sub_div,abs_div,div_le_iff₀ ga]
    have he' := selected_error f (smooth_deriv h j 3) b small sel pos hw
    change |g (a+shift (d*W)) - quad g a (d*W)| ≤ _ at he'
    linarith

#print axioms smooth_deriv
#print axioms smooth_row
end TraceWindow
