import Passage
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory
noncomputable section
namespace Modes
def atom (r : ℝ) (n : ℕ) := (1-r)/(1+r)*r^n

theorem falling {r : ℝ} (p : 0 ≤ r) (h : r ≤ 1) (k : ℕ) :
    0 ≤ atom r k ∧ atom r k ≤ 1 ∧ atom r (k+1) ≤ atom r k := by
  have m : 0 ≤ (1-r)/(1+r) := div_nonneg (by linarith) (by linarith)
  unfold atom
  refine ⟨mul_nonneg m (pow_nonneg p _),?_,?_⟩
  · apply (mul_le_of_le_one_right m (pow_le_one₀ p h)).trans
    exact (div_le_one (by linarith : 0 < 1+r)).mpr (by linarith)
  · rw [pow_succ,← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) h

theorem first {r : ℝ} (p : 0 ≤ r) : atom r 1 ≤ 3/16 := by
  unfold atom
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < 1+r)]
  nlinarith [sq_nonneg (32*r-13)]

theorem floor_sum {r : ℝ} (p : 0 ≤ r) (h : r ≤ 1) (k : ℕ) :
    ((k:ℝ)+1)*((1-r)*r^k) ≤ 1-r^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have d : (1-r)*r^(k+1) ≤ (1-r)*r^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p h (Nat.le_succ k)) (by linarith)
    rw [Nat.cast_succ, pow_succ r (k+1)]
    linarith only [ih, mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (k:ℝ)+1)]

theorem tail {r : ℝ} (p : 0 ≤ r) (h : r ≤ 1) (k : ℕ) :
    atom r k ≤ 1/((k:ℝ)+1) := by
  have e := floor_sum p h k
  apply le_trans (b:=(1-r)*r^k)
  · unfold atom
    exact mul_le_mul_of_nonneg_right (div_le_self (by linarith) (by linarith)) (by positivity)
  · rw [le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)]
    linarith only [e,pow_nonneg p (k+1)]

theorem normalized (c v m e : ℝ) (hm : |m| ≤ 1) (hv : 3/16 ≤ v)
    (num : |c-3/8*m| ≤ e) (den : |v-3/8| ≤ e) :
    |c/v-m| ≤ 32/3*e := by
  have p : 0 < v := by linarith
  rw [div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
  have b : |m*(v-3/8)| ≤ e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans den
  have a := abs_le.mp num
  have d := abs_le.mp b
  have he : 0 ≤ e := (abs_nonneg _).trans num
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg he (sub_nonneg.mpr hv)]

#print axioms falling
#print axioms first
#print axioms floor_sum
#print axioms tail
#print axioms normalized
end Modes
