import Bridge
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
open scoped InnerProductSpace
noncomputable section
namespace Readout

theorem gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (v : ℝ) (cross : inner ℝ x y = v) : v^2 ≤ ‖x‖^2*‖y‖^2 := by
  rw [← cross, ← mul_pow]
  exact sq_le_sq.mpr (by simpa using abs_real_inner_le_norm x y)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H)

theorem visible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (p : H) (z : ℝ) (live : 0 < ‖p‖^2)
    (cross : inner ℝ x y = ‖p‖^2)
    (joint : ‖x‖^2 = inner ℝ p (T p)) (high : inner ℝ p (T p) ≤ ‖p‖^2)
    (variance : z^2 ≤ 50*‖p‖^2)
    (diagonal : ‖y‖^2 ≤ ‖x‖^2 + 156*z^2 ∨ ‖y‖^2 ≤ ‖x‖^2 + 60*‖p‖^2 + 148*z^2) :
    ‖p‖ ≤ 7801*‖T p‖ := by
  have b := Warm.warm_bound z _ _ _ live (sq_nonneg _) (joint.trans_le high)
    (gram x y _ cross) variance diagonal
  have c := joint.trans_le (real_inner_le_norm p (T p))
  have pos := (sq_pos_iff.mp live)
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg p) (Ne.symm pos))
  linarith

theorem transfer (p g : H) (e : ℝ) (live : ‖p‖ ≤ 7801*‖T p‖)
    (noise : ‖T (g - p)‖ ≤ e) :
    ‖p‖ ≤ 7801 * (‖T g‖ + e) := by
  rw [map_sub] at noise
  exact live.trans (mul_le_mul_of_nonneg_left
    ((norm_le_norm_add_norm_sub (T g) (T p)).trans (add_le_add le_rfl noise)) (by norm_num))

theorem strong (p g : H) (contract : ‖T‖ ≤ 1)
    (live : ‖p‖ ≤ 7801 * ‖T p‖) (small : 15602*‖g-p‖ ≤ ‖p‖) :
    ‖g‖ ≤ 15603 * ‖T g‖ := by
  have n := T.le_of_opNorm_le contract (g-p)
  rw [one_mul] at n
  have b := transfer T p g _ live n
  have w := norm_le_norm_add_norm_sub p g
  rw [norm_sub_rev] at w
  linarith

#print axioms gram
#print axioms visible
#print axioms transfer
#print axioms strong
end Readout
