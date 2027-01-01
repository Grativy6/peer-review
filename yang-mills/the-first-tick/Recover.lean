import Modes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
open scoped InnerProductSpace
noncomputable section
namespace Recover
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def unit (f : H) := ‖f‖⁻¹ • f
def signal (S : H →L[ℝ] H) (f : H) := inner ℝ (unit f) (S (unit f))

theorem one (f : H) (live : 0 < ‖f‖) : ‖unit f‖ = 1 := by
  rw [unit,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ live.ne']

theorem nearby (f g : H) (hf : 0 < ‖f‖) (hg : 0 < ‖g‖) :
    ‖f‖ * ‖unit f-unit g‖ ≤ 2*‖f-g‖ := by
  have a (x : H) (p : 0 < ‖x‖) : ‖x‖ • unit x = x := by
    rw [unit, smul_smul,mul_inv_cancel₀ p.ne',one_smul]
  rw [← Real.norm_of_nonneg (norm_nonneg f), ← norm_smul,
    smul_sub,a f hf]
  have h := norm_sub_le_norm_sub_add_norm_sub f g (‖f‖ • unit g)
  have e : g - ‖f‖ • unit g = (‖g‖-‖f‖) • unit g := by rw [sub_smul,a g hg]
  rw [e,norm_smul,one g hg,mul_one,Real.norm_eq_abs] at h
  have u := abs_norm_sub_norm_le g f
  rw [norm_sub_rev g f] at u
  linarith

theorem return_error (T : H →L[ℝ] H) (h : ‖T‖ ≤ 1) (f g : H)
    (hf : 0 < ‖f‖) (hg : 0 < ‖g‖) :
    ‖f‖ * |signal T f - signal T g| ≤ 4 * ‖f-g‖ := by
  have low (x : H) : ‖T x‖ ≤ ‖x‖ := by simpa using T.le_of_opNorm_le h x
  have s : signal T f - signal T g =
      inner ℝ (unit f - unit g) (T (unit f)) + inner ℝ (unit g) (T (unit f - unit g)) := by
    rw [inner_sub_left,map_sub,inner_sub_right,signal,signal]
    ring
  have a := (abs_real_inner_le_norm (unit f-unit g) (T (unit f))).trans
    (mul_le_mul_of_nonneg_left (low _ |>.trans_eq (one f hf)) (norm_nonneg _))
  have b := abs_real_inner_le_norm (unit g) (T (unit f-unit g))
  rw [one g hg,one_mul] at b
  have r : |signal T f - signal T g| ≤ 2 * ‖unit f-unit g‖ := by
    rw [s]
    exact (abs_add_le _ _).trans (by linarith only [a,b.trans (low _)])
  linarith only [mul_le_mul_of_nonneg_left r hf.le,nearby f g hf hg]

#print axioms one
#print axioms nearby
#print axioms return_error
end Recover
