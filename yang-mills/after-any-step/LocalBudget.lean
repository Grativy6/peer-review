import LocalMove
import Spin
/-! Price one link by its own orbit. Other link marginals may be arbitrary. -/
open MeasureTheory BothTurns Pool SiteFloor
open scoped Topology
noncomputable section
namespace AfterStep
set_option maxHeartbeats 1800000
variable {X G : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure X) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsMulLeftInvariant]

variable (T : G → X) (ct : Continuous T) (mulT : ∀ g h, T (g*h) = T g*T h)
    (one : T 1 = 1) {w : X → ℝ} (cw : Continuous w) (wp : ∀ x, 0 < w x)
    {R : ℝ} (hr : 0 < R) (cmp : ∀ g x, w (T g*x) ≤ R*w x)
    {A : Set G} {n : ℕ} (bn : Budget A n) (ac : IsCompact A) (an : A.Nonempty)

include ct mulT one cw wp hr cmp bn ac an in
theorem local_budget (f : C(X,ℝ)) :
    ∃ g ∈ A, (∫ x, w x * (f x - spin ρ T f x)^2 ∂μ) ≤
      (R^2*(n:ℝ)^2)*stepEnergy μ w f (T g) := by
  have cf := f.continuous
  have e : Continuous (fun g => stepEnergy μ w f (T g)) := by
    have c : Continuous (Function.uncurry
        (fun g x => w x * (f x - f (T g*x))^2)) := by unfold Function.uncurry; fun_prop
    unfold stepEnergy
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ:=μ) c isCompact_univ)
  obtain ⟨g,ga,big⟩ := ac.exists_isMaxOn an e.continuousOn
  refine ⟨g,ga,spin_bound μ ρ T ct cw wp cf ?_⟩
  let q := spin ρ T w
  have cq : Continuous q := spin_cont ρ T ct cw
  have rev (z : G) : T z⁻¹ = (T z)⁻¹ :=
    inv_eq_of_mul_eq_one_right (by rw [← mulT,mul_inv_cancel,one]) |>.symm
  have upper (x) : q x ≤ R*w x := by
    have c : Continuous (fun z => w ((T z)⁻¹*x)) := by fun_prop
    have le : q x ≤ ∫ _ : G, R*w x ∂ρ := by
      apply integral_mono (int ρ c) (integrable_const _)
      intro z
      exact (show w ((T z)⁻¹*x) ≤ R*w x by rw [← rev]; exact cmp _ _)
    simpa using le
  have lower (x) : w x ≤ R*q x := by
    have c : Continuous (fun z => R*w ((T z)⁻¹*x)) := by fun_prop
    have le : (∫ _ : G, w x ∂ρ) ≤ ∫ z : G, R*w ((T z)⁻¹*x) ∂ρ := by
      apply integral_mono (integrable_const _) (int ρ c)
      intro z
      simpa only [mul_inv_cancel_left] using cmp z ((T z)⁻¹*x)
    rw [integral_const_mul] at le
    simpa only [q,spin,integral_const,probReal_univ,one_smul] using le
  have pq (x) : 0 < q x := pos_of_mul_pos_right ((wp x).trans_le (lower x)) hr.le
  have hb : 0 ≤ stepEnergy μ w f (T g) :=
    integral_nonneg fun x => mul_nonneg (wp _).le (sq_nonneg _)
  intro k
  rw [← rev]
  exact compare_rotations μ T mulT one cw cq cf pq (spin_fixed ρ T mulT w) hr lower upper
    bn hb (fun z hz => big hz) k⁻¹

#print axioms local_budget
end AfterStep
