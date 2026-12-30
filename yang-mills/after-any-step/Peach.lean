import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! A scalar companion for Pear.v. r is squared norm, not norm. -/
namespace AfterStep
variable (r : ℕ → ℝ) (pos : ∀ i, 0 < r i)
    (curve : ∀ i, r (i+1)^2 ≤ r i * r (i+2))
    {c : ℝ} (hc : 0 ≤ c) (first : r 0 * c ≤ r 1)

include pos curve first in
theorem propagate (k : ℕ) : r k * c ≤ r (k+1) := by
  induction k with
  | zero => exact first
  | succ k ih =>
    apply le_of_mul_le_mul_left _ (pos k)
    linarith only [curve k, mul_le_mul_of_nonneg_right ih (pos (k+1)).le]

include pos curve hc first in
theorem later (t s : ℕ) : r t * c^s ≤ r (t+s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih hc).trans (propagate r pos curve first _)

include pos curve hc first in
theorem observed (J : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (score : ∀ i, b * r i ≤ J i) (t s : ℕ) :
    b * c^s * r t ≤ J (t+s) := by
  rw [mul_assoc,mul_comm (c^s)]
  exact (mul_le_mul_of_nonneg_left (later r pos curve hc first t s) hb).trans (score _)

theorem retained {A D J h q : ℝ} (positive : 0 ≤ q)
    (raw : h*r 0 ≤ A) (loss : D ≤ (1-q)*A) (identity : A = J+D) :
    q*h*r 0 ≤ J := by
  linarith only [mul_le_mul_of_nonneg_left raw positive,loss,identity]

include pos curve first in
theorem back {B d : ℝ} (hB : 0 < B) (k : ℕ)
    (pay : d * r k ≤ B * (r k - r (k+1))) : d ≤ B*(1-c) := by
  apply le_of_mul_le_mul_right _ (pos k)
  linarith only [pay,mul_le_mul_of_nonneg_left (propagate r pos curve first k) hB.le]

#print axioms back
#print axioms propagate
#print axioms later
#print axioms observed
#print axioms retained
end AfterStep
