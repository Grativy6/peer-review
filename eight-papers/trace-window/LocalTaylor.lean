import Select
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! A quadratic response in z=dW for a real-valued translated sum.
The remainder is controlled uniformly on the whole translation interval. -/
noncomputable section
open Set
namespace TraceWindow

def shift (z : ℝ) := -Real.log (1+z)

theorem log_errors {z d : ℝ} (small : d ≤ 1/2) (hz : |z| ≤ d) :
    |shift z| ≤ 2*d ∧ |shift z+z| ≤ 2*d^2 ∧ |shift z+z-z^2/2| ≤ 2*d^3 := by
  have h : |-z| < 1 := by rw [abs_neg];linarith
  have gen (n : ℕ) : |(∑ i ∈ Finset.range n, (-z)^(i+1) / ((i:ℝ)+1)) + Real.log (1+z)|
      ≤ 2*d^(n+1) := by
    have e := Real.abs_log_sub_add_sum_range_le h n
    rw [sub_neg_eq_add,abs_neg] at e
    apply e.trans
    rw [div_le_iff₀ (by linarith : 0 < 1-|z|)]
    have h0 := (abs_nonneg z).trans hz
    have up := pow_le_pow_left₀ (abs_nonneg z) hz (n+1)
    nlinarith [mul_nonneg (pow_nonneg h0 (n+1)) (show 0 ≤ 1/2-|z| by linarith)]
  have e0 := gen 0
  have e1 := gen 1
  have e2 := gen 2
  norm_num [Finset.sum_range_succ] at e0 e1 e2
  unfold shift
  rw [abs_neg]
  refine ⟨e0,?_,?_⟩
  · rw [abs_le];constructor <;> linarith [abs_le.mp e1]
  · rw [abs_le];constructor <;> linarith [abs_le.mp e2]

theorem local_taylor (g : ℝ → ℝ) (s : ContDiff ℝ 3 g)
    (a t : ℝ) {C : ℝ}
    (bd : ∀ x, |x-a| ≤ |t| → |iteratedDeriv 3 g x| ≤ C) :
    |g (a+t) - (g a + iteratedDeriv 1 g a*t + iteratedDeriv 2 g a*t^2/2)| ≤
    C*|t|^3/6 := by
  by_cases eq : a = a+t
  · have : t=0 := by linarith
    simp [this]
  have s3 : ContDiffOn ℝ ((2:ℕ)+1) g (uIcc a (a+t)) := s.contDiffOn
  obtain ⟨x,hx,r⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) eq s3
  have in1 := iteratedDerivWithin_eq_iteratedDeriv (n:=1) (uniqueDiffOn_uIcc eq)
    (s.contDiffAt.of_le (by norm_num)) left_mem_uIcc
  have in2 := iteratedDerivWithin_eq_iteratedDeriv (n:=2) (uniqueDiffOn_uIcc eq)
    (s.contDiffAt.of_le (by norm_num)) left_mem_uIcc
  have near : |x-a| ≤ |t| := by
    have he : x ∈ uIcc a (a+t) := Ioo_subset_Icc_self hx
    rw [mem_uIcc] at he
    rcases he with he|he
    · rw [abs_of_nonneg (by linarith : 0 ≤ x-a),abs_of_nonneg (by linarith : 0 ≤ t)];linarith
    · rw [abs_of_nonpos (by linarith : x-a ≤ 0),abs_of_nonpos (by linarith : t ≤ 0)];linarith
  have exactTaylor : g (a+t) - (g a + iteratedDeriv 1 g a*t + iteratedDeriv 2 g a*t^2/2)
      = iteratedDeriv 3 g x*t^3/6 := by
    rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval] at r
    norm_num [in1,in2, Nat.factorial] at r
    rw [iteratedDeriv_one]
    linarith
  rw [exactTaylor,abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]
  gcongr
  exact bd x near

end TraceWindow
