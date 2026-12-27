import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar consequences of the rank law in Lemma 5.2(2).
For a target consisting of additional edges, b is their total
weight AFTER removing overlap with the retained set. -/
open Finset
namespace Erasure

theorem clipped_difference (a b : ℝ) (hb : 0 ≤ b) :
    min 1 (a+b) - min 1 a = min (max 0 (1-a)) b := by
  rcases le_total 1 a with h|h
  · rw [min_eq_left (by linarith : 1 ≤ a+b), min_eq_left h,
        max_eq_left (by linarith : 1-a ≤ 0),min_eq_left hb,sub_self]
  rw [min_eq_right h,max_eq_right (by linarith : 0 ≤ 1-a)]
  rcases le_total (1-a) b with k|k
  · rw [min_eq_left (by linarith : 1 ≤ a+b),min_eq_left k]
  · rw [min_eq_right (by linarith : a+b ≤ 1),min_eq_right k]
    ring

theorem target_bound {a b μ x y e f : ℝ} (hb : 0 ≤ b)
    (kept : |x - μ*min 1 a| ≤ e) (joint : |y - μ*min 1 (a+b)| ≤ f) :
    |y-x-μ*min (max 0 (1-a)) b| ≤ e+f := by
  rw [← clipped_difference a b hb,abs_le]
  constructor <;> linarith [abs_le.mp kept,abs_le.mp joint]

theorem separated {a b μ x y e f : ℝ} (hb : 0 ≤ b)
    (kept : |x - μ*min 1 a| ≤ e) (joint : |y - μ*min 1 (a+b)| ≤ f)
    (room : e+f < μ*min (max 0 (1-a)) b) : x < y := by
  linarith [abs_le.mp (target_bound hb kept joint)]

theorem deficit {μ a v x e f : ℝ}
    (src : |v-μ| ≤ e) (kept : |x-μ*min 1 a| ≤ f) :
    |(v-x)-μ*max 0 (1-a)| ≤ e+f := by
  have id : max 0 (1-a) = 1 - min 1 a := by
    rcases le_total 1 a with h|h
    · rw [min_eq_left h,max_eq_left (by linarith : 1-a ≤ 0),sub_self]
    · rw [min_eq_right h,max_eq_right (by linarith : 0 ≤ 1-a)]
  rw [id,abs_le]
  constructor <;> linarith [abs_le.mp src,abs_le.mp kept]

theorem aggregate {ι : Type*} (s : Finset ι) (μ a v x : ι → ℝ) (e f : ℝ)
    (mass : ∑ i ∈ s, μ i = 1)
    (src : ∀ i ∈ s, |v i-μ i| ≤ μ i*e)
    (kept : ∀ i ∈ s, |x i-μ i*min 1 (a i)| ≤ μ i*f) :
    |(∑ i ∈ s, (v i-x i)) - ∑ i ∈ s, μ i*max 0 (1-a i)| ≤ e+f := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ s, (μ i*e + μ i*f) :=
      sum_le_sum fun i hi => deficit (src i hi) (kept i hi)
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,mass,one_mul,one_mul]

/-- A positive gap between zero and every nonzero possible length
turns a sufficiently small upper bound into an exact zero. -/
theorem granularity {gap err loss : ℝ} (discrete : loss = 0 ∨ gap ≤ loss)
    (bound : loss ≤ err) (small : err < gap) : loss = 0 :=
  discrete.resolve_right (not_le.mpr (bound.trans_lt small))

#print axioms clipped_difference
#print axioms target_bound
#print axioms separated
#print axioms deficit
#print axioms aggregate
#print axioms granularity
end Erasure
