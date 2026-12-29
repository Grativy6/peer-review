import HaarStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
If right-shifting the single-link tilt in opposite directions has
bounded logarithmic curvature, averaging contracts every mean-zero
Hilbert-space orbit. The constant depends on the root cost, not its dimension.
-/
open MeasureTheory Real YM.Variance
noncomputable section
namespace OrbitMix

def rate (n : ℕ) := 1/(16*(n:ℝ)^2)
theorem decay {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx : 0 ≤ x)
    (price : 2*y^2 ≤ 16*(n:ℝ)^2*(y^2-x^2)) :
    x ≤ Real.exp (-(rate n))*|y| := by
  have np : (0:ℝ) < n := by positivity
  have id : (16*(n:ℝ)^2)*rate n = 1 := by unfold rate;field_simp
  have s : x^2 ≤ (1-2*rate n)*y^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 16*(n:ℝ)^2 by positivity)
    linarith only [price,congrArg (fun z : ℝ => z*y^2) id]
  apply (sq_le_sq₀ hx (by positivity)).mp
  rw [mul_pow,sq_abs, sq (Real.exp _),← Real.exp_add]
  have v := Real.add_one_le_exp (-(rate n)+ -(rate n))
  exact s.trans (mul_le_mul_of_nonneg_right (by linarith only [v]) (sq_nonneg _))

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem contract (ν : Measure G) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]
    (μ : Measure G) [IsProbabilityMeasure μ]
    (p : G → ℝ) (cp : Continuous p) (pos : ∀ x, 0 < p x)
    (law : ∀ f : G → ℝ, Continuous f → (∫ x, p x * f x ∂ν) = ∫ x, f x ∂μ)
    (n : ℕ) (hn : 0 < n)
    (steps : ∀ g : G, ∃ h : G, (h^2)^n=g ∧
      ∀ x, 2*log (p x)-1 ≤ log (p (x*h))+log (p (x*h⁻¹)))
    (F : G → V) (cf : Continuous F)
    (shift : ∀ x y z, ‖F (x*y)-F (x*z)‖ = ‖F y - F z‖)
    (norm : ∀ x, ‖F x‖ = ‖F 1‖) (zero : (∫ x, F x ∂ν) = 0) :
    ‖∫ x, F x ∂μ‖ ≤ Real.exp (-(rate n))*‖F 1‖ := by
  have l2 (γ : Measure G) [IsProbabilityMeasure γ] : MemLp F 2 γ :=
    cf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have uniform (γ : Measure G) [IsProbabilityMeasure γ] :
      (∫ x, ‖F x‖^2 ∂γ) = ‖F 1‖^2 := by
    calc
      _ = ∫ _ : G, ‖F 1‖^2 ∂γ := integral_congr_ae (Filter.Eventually.of_forall
        (fun x => congrArg (fun r : ℝ => r^2) (norm x)))
      _ = _ := by simp
  have one : (∫ x, p x ∂ν) = 1 := by simpa using law (fun _ => 1) continuous_const
  have over : ∀ g : G, ∃ h : G, (h^2)^n=g ∧
      ∀ x, p x ≤ 2*√(p (x*h))*√(p (x*h⁻¹)) := by
    intro g
    obtain ⟨h,e,b⟩ := steps g
    exact ⟨h,e,fun x => HaarStep.log_overlap (pos _) (pos _) (pos _) (b x)⟩
  have t := HaarStep.orbit_price F (∫ x, F x ∂μ) shift ν cf p cp
    (fun x => (pos x).le) one n over
  have a := shifted_moment (l2 ν) (F 1)
  rw [zero,uniform,sub_zero,norm_zero,zero_pow (by decide),sub_zero] at a
  rw [a,law (fun x => ‖F x - ∫ y, F y ∂μ‖^2) (by fun_prop),
    shifted_moment (l2 μ),uniform,sub_self,norm_zero,zero_pow (by decide),add_zero] at t
  have c := decay (y:=‖F 1‖) hn (norm_nonneg (∫ x, F x ∂μ))
    (by linarith only [t])
  rwa [abs_of_nonneg (norm_nonneg _)] at c

#print axioms decay
#print axioms contract
end OrbitMix

