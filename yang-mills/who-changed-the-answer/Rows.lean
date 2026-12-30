import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace Separate
/-! A quadratic credit for each reader rules out cancellation by opposite signs alone. -/
def Pays (R s c j : ℝ) := ∀ k : ℝ, 2*k*c-k^2*R*s ≤ j
theorem row_square {R s c j : ℝ} (hr : 0 < R) (hs : 0 ≤ s) (pay : Pays R s c j) :
    c^2 ≤ R*s*j := by
  rcases hs.eq_or_lt with h|h
  · rw [← h, mul_zero, zero_mul]
    by_contra! e
    have ne : c ≠ 0 := by intro z; simp [z] at e
    have t := pay ((j+1)/(2*c))
    rw [← h,mul_zero,sub_zero] at t
    field_simp at t
    linarith
  have t := pay (c/(R*s))
  field_simp at t
  linarith

def retained (t s c : ℝ) := if t*s ≤ |c| then s else 0

theorem row_kept {R s c j : ℝ} (hr : 0 < R) (hs : 0 ≤ s) (pay : Pays R s c j)
    {t : ℝ} (ht : 0 ≤ t) : t^2*retained t s c ≤ R*j := by
  have nj : 0 ≤ j := by simpa using pay 0
  unfold retained
  split
  · next h =>
    rcases hs.eq_or_lt with eq|p
    · rw [← eq,mul_zero]; exact mul_nonneg hr.le nj
    have a := pow_le_pow_left₀ (mul_nonneg ht hs) h 2
    rw [sq_abs,mul_pow] at a
    apply le_of_mul_le_mul_right _ p
    linarith only [a,row_square hr hs pay]
  rw [mul_zero]; exact mul_nonneg hr.le nj

def addRows (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => addRows f n + f n

theorem all_rows (R t : ℝ) (hr : 0 < R) (ht : 0 ≤ t) (n : ℕ) (s c j : ℕ → ℝ)
    (legal : ∀ i < n, 0 ≤ s i ∧ Pays R (s i) (c i) (j i)) :
    t^2 * addRows (fun i => retained t (s i) (c i)) n ≤ R * addRows j n := by
  induction n with
  | zero => simp [addRows]
  | succ n ih =>
    simp only [addRows]
    rw [mul_add,mul_add]
    exact add_le_add (ih (fun i hi => legal i (by omega)))
      (row_kept hr (legal n (by omega)).1 (legal n (by omega)).2 ht)

theorem surviving_share (R t d E S J : ℝ) (hr : 0 < R)
    (en : d*E ≤ S) (paid : t^2*S ≤ R*J) : (t^2*d/R)*E ≤ J := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left en (sq_nonneg t),paid]

theorem necessary {R t a E S J : ℝ} (hr : 0 < R) (paid : t^2*S ≤ R*J)
    (_ht : 0 < t) (low : J < (t^2*a/R)*E) : S < a*E := by
  by_contra! h
  exact low.not_ge (surviving_share _ _ _ _ _ _ hr h paid)

#print axioms row_square
#print axioms row_kept
#print axioms all_rows
#print axioms surviving_share
#print axioms necessary
end Separate
end
