import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
open scoped InnerProductSpace
noncomputable section
namespace Difference
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Submodule ℂ H} (D : V →ₗ[ℂ] H) (Ω : V)

def remainder (x : V) := x - (inner ℂ Ω.val x.val) • Ω
def priceOf (x : V) := (inner ℂ x.val (D x)).re
def weight (x : V) := ‖x.val‖^2 - ‖inner ℂ Ω.val x.val‖^2

variable (symm : ∀ x y : V, inner ℂ x.val (D y) = inner ℂ (D x) y.val)
   (zero : D Ω = 0) (unit : ‖Ω.val‖ = 1)

include unit in
theorem square (x : V) :
    inner ℂ Ω.val (remainder Ω x).val = 0 ∧
    ‖(remainder Ω x).val‖^2 = weight Ω x := by
  change inner ℂ Ω.val (x.val - inner ℂ Ω.val x.val • Ω.val) = 0 ∧
    ‖x.val - inner ℂ Ω.val x.val • Ω.val‖^2 = _
  constructor
  · rw [inner_sub_right, inner_smul_right,inner_self_eq_norm_sq_to_K,unit]
    simp
  · rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,norm_smul,unit,mul_one,← inner_conj_symm x.val Ω.val]
    rw [Complex.mul_conj, ← Complex.sq_norm]
    simp only [weight,RCLike.re_to_complex,Complex.ofReal_re]
    ring

include symm zero in
theorem unchanged (x : V) : priceOf D (remainder Ω x) = priceOf D x := by
  unfold priceOf remainder
  rw [map_sub, map_smul, zero, smul_zero, sub_zero]
  change (inner ℂ (x.val - _ • Ω.val) (D x)).re = _
  rw [inner_sub_left, inner_smul_left, symm Ω x, zero, inner_zero_left, mul_zero, sub_zero]

include symm zero unit in
theorem energy_iff (m : ℝ) :
    (∀ x : V, inner ℂ Ω.val x.val = 0 → m*‖x.val‖^2 ≤ priceOf D x) ↔
    ∀ x : V, m*weight Ω x ≤ priceOf D x := by
  constructor
  · intro h x
    obtain ⟨ort,e⟩ := square Ω unit x
    have h' := h _ ort
    rw [e,unchanged D Ω symm zero] at h'
    exact h'
  · intro h x ort
    simpa [weight,ort] using h x

#print axioms square
#print axioms unchanged
#print axioms energy_iff
end Difference
