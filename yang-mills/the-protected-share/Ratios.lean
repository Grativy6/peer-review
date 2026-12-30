import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Guard
noncomputable section
theorem sharp_row {s c D : ℝ} (hit : c = s)
    (test : ∀ k : ℝ, 2*k*c - k^2*s ≤ D) : s ≤ D := by
  linarith only [hit,test 1]

theorem strong_row {s c D t : ℝ} (t0 : 0 ≤ t) (hit : t*s ≤ |c|)
    (test : ∀ k : ℝ, 2*k*c - k^2*s ≤ D) : t^2*s ≤ D := by
  rcases le_total 0 c with h|h
  · rw [abs_of_nonneg h] at hit
    linarith only [mul_le_mul_of_nonneg_left hit t0,test t]
  rw [abs_of_nonpos h] at hit
  linarith only [mul_le_mul_of_nonneg_left hit t0,test (-t)]

theorem two_sided {M D S K H : ℝ} (mp : 0 < M) (dp : 0 ≤ D) (sp : 0 < S)
    (_kp : 0 < K) (hp : 0 < H) (low : M ≤ K*S) (high : S ≤ H*M) :
    (D/M)/H ≤ D/S ∧ D/S ≤ K*(D/M) := by
  constructor
  · rw [← div_mul_eq_div_div,div_le_div_iff₀ (by positivity) sp]
    linarith only [mul_le_mul_of_nonneg_left high dp]
  · rw [← mul_div_assoc,div_le_div_iff₀ sp mp]
    linarith only [mul_le_mul_of_nonneg_left low dp]

theorem price_share {D S q Q L R : ℝ} (dp : 0 ≤ D) (sp : 0 < S)
    (qp : 0 ≤ q) (Qp : 0 < Q) (lp : 0 < L) (rp : 0 < R)
    (a : D ≤ L*q) (b : q ≤ R*D) (c : S ≤ L*Q) (d : Q ≤ R*S) :
    (D/S)/(L*R) ≤ q/Q ∧ q/Q ≤ L*R*(D/S) := by
  constructor
  · rw [← div_mul_eq_div_div,div_le_div_iff₀ (by positivity) Qp]
    linarith only [mul_le_mul_of_nonneg_left d dp,
      mul_le_mul_of_nonneg_right a (mul_pos rp sp).le]
  · rw [← mul_div_assoc,div_le_div_iff₀ Qp sp]
    linarith only [mul_le_mul_of_nonneg_left c qp,
      mul_le_mul_of_nonneg_right b (mul_pos lp Qp).le]

def HasFloor (f : ℕ → ℕ → ℝ) :=
  ∃ b > (0:ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t, b ≤ f n t

theorem floor_iff (x y : ℕ → ℕ → ℝ) {L R : ℝ} (lp : 0 < L) (rp : 0 < R)
    (bounds : ∀ n t, x n t / L ≤ y n t ∧ y n t ≤ R*x n t) :
    HasFloor x ↔ HasFloor y := by
  constructor
  · rintro ⟨b,bp,n₀,h⟩
    exact ⟨b/L,div_pos bp lp,n₀,fun n hn t =>
      (div_le_div_of_nonneg_right (h n hn t) lp.le).trans (bounds n t).1⟩
  · rintro ⟨b,bp,n₀,h⟩
    refine ⟨b/R,div_pos bp rp,n₀,fun n hn t => ?_⟩
    rw [div_le_iff₀ rp,mul_comm]
    exact (h n hn t).trans (bounds n t).2

#print axioms sharp_row
#print axioms strong_row
#print axioms two_sided
#print axioms price_share
#print axioms floor_iff
end
end Guard
