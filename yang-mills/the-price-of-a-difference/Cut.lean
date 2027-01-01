import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed

/-! Keep only the positive lead in an ordered comparison. -/
noncomputable section
namespace Difference

def change (s t : ℝ) := (max s 0 - max t 0)^2 + (max (-s) 0 - max (-t) 0)^2

theorem split (s t : ℝ) :
    (s-t)^2 ≤ 2*change s t ∧ change s t ≤ (s-t)^2 := by
  unfold change
  rcases le_total s 0 with a|a <;> rcases le_total t 0 with b|b
  · rw [max_eq_right a, max_eq_right b, max_eq_left (neg_nonneg.mpr a), max_eq_left (neg_nonneg.mpr b)]
    constructor <;> nlinarith [sq_nonneg (s-t)]
  · rw [max_eq_right a, max_eq_left b, max_eq_left (neg_nonneg.mpr a), max_eq_right (neg_nonpos.mpr b)]
    constructor <;> nlinarith [sq_nonneg (s+t), mul_nonpos_of_nonpos_of_nonneg a b]
  · rw [max_eq_left a, max_eq_right b, max_eq_right (neg_nonpos.mpr a), max_eq_left (neg_nonneg.mpr b)]
    constructor <;> nlinarith [sq_nonneg (s+t), mul_nonpos_of_nonneg_of_nonpos a b]
  · rw [max_eq_left a, max_eq_left b, max_eq_right (neg_nonpos.mpr a), max_eq_right (neg_nonpos.mpr b)]
    constructor <;> nlinarith [sq_nonneg (s-t)]

def bill (a b c d : ℝ) := (change (a-c) (b-d) + change (a-d) (b-c))/4

theorem bracket (a b c d : ℝ) :
    ((a-b)^2+(c-d)^2)/4 ≤ bill a b c d ∧ bill a b c d ≤ ((a-b)^2+(c-d)^2)/2 := by
  have h := split (a-c) (b-d)
  have k := split (a-d) (b-c)
  unfold bill
  constructor <;> linarith

theorem sharp :
    bill 1 0 0 1 = 1/2 ∧ bill 2 1 0 0 = 1/2 := by
  norm_num [bill, change, max_def]

theorem price (p m e d : ℝ) (hm : 0 ≤ m)
    (paid : m*p ≤ e) (detector : d^2 ≤ 4*p) : m*d^2 ≤ 4*e := by
  linarith only [mul_le_mul_of_nonneg_left detector hm, paid]

theorem outside (p m e : ℝ) (hp : 0 < p) : m ≤ e / p ↔ m*p ≤ e :=
  le_div_iff₀ hp

#print axioms split
#print axioms bracket
#print axioms sharp
#print axioms price
#print axioms outside
end Difference
