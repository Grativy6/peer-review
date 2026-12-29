import Tilt
import TorusGridTest

/-! Use the original truncatedSlab of Shabir, Gunara and Faizal.
The expansion, normalization and finite row space are unchanged at a
fixed degree. Compare WilsonSectorTaylor.truncated_slab_relative in the
release. The new ingredient is a freely optimized exponential tilt. -/
open MeasureTheory Module YM.Wilson Real
open scoped ComplexOrder
noncomputable section
namespace Tilt
variable {E G W : Type*} [Fintype E] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : G →* (W ≃ₗᵢ[ℂ] W)) (hρ : ∀ x : W, Continuous (fun g => ρ g x))
    (β : ℝ) (B : C(E → G,ℝ))

/-- Pull the common scalar out of the exact Wilson row. -/
theorem factor (x y : E → G) :
    slabKernel ρ hρ β B x y =
      ((exp (-B x/2-β*(Fintype.card E:ℝ))*
        exp (β*(slabScore ρ x y+(Fintype.card E:ℝ))) * exp (-B y/2) : ℝ) : ℂ) := by
  have id : β*slabScore ρ x y = ∑ i, β/(finrank ℂ W:ℝ) *
      (character ρ (x i * (y i)⁻¹)).re := by
    unfold slabScore
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [← Real.exp_add,show -B x/2-β*(Fintype.card E:ℝ) +
    β*(slabScore ρ x y+(Fintype.card E:ℝ)) = -B x/2+β*slabScore ρ x y by ring,
    Real.exp_add,id,Real.exp_sum]
  rfl

theorem relative (hβ : 0 ≤ β) {n : ℕ} {ε : ℝ}
    (ok : Budget (2*β*(Fintype.card E:ℝ)) ε n) (x y : E → G) :
    ‖slabKernel ρ hρ β B x y - truncatedSlab ρ hρ β B n x y‖ ≤
      ε * ‖slabKernel ρ hρ β B x y‖ := by
  let z := β*(slabScore ρ x y + (Fintype.card E:ℝ))
  obtain ⟨lo,hi⟩ := abs_le.mp (slab_score_abs ρ x y)
  have hz : 0 ≤ z := mul_nonneg hβ (by linarith)
  have cap : z ≤ 2*β*(Fintype.card E:ℝ) := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_left hi hβ]
  let l := exp (-B x/2-β*(Fintype.card E:ℝ))
  let r := exp (-B y/2)
  have pos : 0 ≤ l := (exp_pos _).le
  have ps : 0 ≤ r := (exp_pos _).le
  rw [factor]
  change ‖((l*exp z*r:ℝ):ℂ)-((l*Shifted.series n z*r:ℝ):ℂ)‖ ≤ ε*‖((l*exp z*r:ℝ):ℂ)‖
  rw [← Complex.ofReal_sub,← sub_mul,← mul_sub,Complex.norm_of_nonneg
    (mul_nonneg (mul_nonneg pos (Shifted.tail hz n).1) ps),Complex.norm_of_nonneg
    (mul_nonneg (mul_nonneg pos (exp_pos _).le) ps)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (error ok hz cap) pos) ps).trans_eq (by ring)

def allowed (N : ℕ) [NeZero N] (b a m : ℝ) (n : ℕ) : Prop :=
  Budget (2*b*(Fintype.card (TorusEdges N):ℝ)) (a*m/2) n

theorem original_ok {N : ℕ} [NeZero N] {b a m : ℝ} {n : ℕ}
    (h : degreeOK N b a m n) : allowed N b a m n := at_two h

#print axioms factor
#print axioms relative
#print axioms original_ok
end Tilt

