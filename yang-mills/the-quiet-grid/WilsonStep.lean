import OrbitMix
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The curvature test for a tilted unit quaternion.
The group parameterization, the root geometry and the staple coefficient
bound are explicit inputs. Compare the general trace proof in LINK.md. -/
open Real Quaternion MeasureTheory
noncomputable section
namespace WilsonStep

theorem opposite (L : ℍ[ℝ] →ₗ[ℝ] ℝ) (x h : ℍ[ℝ]) :
    L (x*h) + L (x*star h) = 2*h.re*L x := by
  rw [← map_add,← mul_add,Quaternion.self_add_star',Quaternion.mul_coe_eq_smul,
    map_smul,smul_eq_mul]

theorem budget (β θ : ℝ) (hb : 0 ≤ β) (n : ℕ) (hn : 0 < n)
    (size : 3*β*π^2 ≤ 2*(n:ℝ)^2) (lo : 0 ≤ θ) (hi : θ ≤ π/(2*n)) :
    12*β*(1-cos θ) ≤ 1 := by
  have p : (0:ℝ) < n := by positivity
  have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2*n)).mp hi
  have t := pow_le_pow_left₀ (by positivity) h 2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^2)
  have price : 1-cos θ ≤ θ^2/2 := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=θ)]
  linarith only [size, mul_le_mul_of_nonneg_left t hb,
    mul_le_mul_of_nonneg_left price (mul_nonneg hb (sq_nonneg (n:ℝ)))]

variable {G : Type*} [Group G] (U : G →* ℍ[ℝ])
  (reverse : ∀ x, U x⁻¹ = star (U x))
  (L : ℍ[ℝ] →ₗ[ℝ] ℝ) (β : ℝ) (hb : 0 ≤ β) (limit : ∀ x, L (U x) ≤ 6*β)
  (p : G → ℝ) (bias : ℝ) (tilt : ∀ x, log (p x) = bias + L (U x))

include reverse hb limit tilt in
theorem six (n : ℕ) (hn : 0 < n) (size : 3*β*π^2 ≤ 2*(n:ℝ)^2)
    (root : ∀ g : G, ∃ h : G, ∃ θ : ℝ, (h^2)^n=g ∧
      (U h).re = cos θ ∧ 0 ≤ θ ∧ θ ≤ π/(2*n)) :
    ∀ g : G, ∃ h : G, (h^2)^n=g ∧
      ∀ x, 2*log (p x)-1 ≤ log (p (x*h))+log (p (x*h⁻¹)) := by
  intro g
  obtain ⟨h,θ,eq,re,lo,hi⟩ := root g
  refine ⟨h,eq,fun x => ?_⟩
  rw [tilt,tilt,tilt,map_mul U,map_mul U,reverse]
  have e := opposite L (U x) (U h)
  rw [re] at e
  linarith only [e,budget β θ hb n hn size lo hi,
    mul_le_mul_of_nonneg_right (limit x) (sub_nonneg.mpr (cos_le_one θ))]

#print axioms opposite
#print axioms budget
#print axioms six
end WilsonStep

