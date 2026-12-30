import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace Guard

theorem slopes (s : ℕ → ℝ)
    (bend : ∀ j, 2 * s (j+1) ≤ 2 + s j + s (j+2)) (k : ℕ) :
    s 1 - s 0 - 2*k ≤ s (k+1) - s k := by
  induction k with
  | zero => simp
  | succ k ih => push_cast;linarith only [ih,bend k]

theorem accumulate (s : ℕ → ℝ)
    (bend : ∀ j, 2 * s (j+1) ≤ 2 + s j + s (j+2)) (k : ℕ) :
    k*(s 1-s 0) - (k:ℝ)*(k-1) ≤ s k - s 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    linarith only [ih,slopes s bend k]

theorem arc (s : ℕ → ℝ) (B : ℝ)
    (bend : ∀ j, 2 * s (j+1) ≤ 2 + s j + s (j+2))
    (range : ∀ j, s j - s 0 ≤ B) (k : ℕ) (live : 0 < k) :
    s 1 - s 0 ≤ B/k + k - 1 := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast live
  apply le_of_mul_le_mul_left _ kp
  rw [mul_sub,mul_sub,mul_add,mul_div_cancel₀ _ kp.ne']
  linarith only [accumulate s bend k,range k]

theorem density (p : ℕ → ℝ) (B : ℝ) (pos : ∀ j, 0 < p j)
    (bend : ∀ j, p (j+1)^2 ≤ Real.exp 2 * p j * p (j+2))
    (width : ∀ j, p j ≤ Real.exp B * p 0) (k : ℕ) (live : 0 < k) :
    p 1 ≤ Real.exp (B/k + k - 1) * p 0 := by
  have curvature (j) : 2 * Real.log (p (j+1)) ≤ 2 + Real.log (p j) + Real.log (p (j+2)) := by
    have h := Real.log_le_log (pow_pos (pos _) _) (bend j)
    rw [Real.log_pow,Real.log_mul (mul_pos (Real.exp_pos _) (pos _)).ne' (pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (pos _).ne', Real.log_exp] at h
    simpa only [Nat.cast_ofNat] using h
  have bound (j) : Real.log (p j) - Real.log (p 0) ≤ B := by
    have h := Real.log_le_log (pos j) (width j)
    rw [Real.log_mul (Real.exp_pos _).ne' (pos _).ne',Real.log_exp] at h
    linarith only [h]
  have h := arc (fun j => Real.log (p j)) B curvature bound k live
  have e := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp h)
  rw [Real.exp_log (pos 1),Real.exp_add,Real.exp_log (pos 0)] at e
  exact e

#print axioms slopes
#print axioms accumulate
#print axioms arc
#print axioms density
end Guard
