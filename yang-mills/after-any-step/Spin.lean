import Orbit
/-! Average over a single compact link group using inverse left turns.
The weight in the displacement estimate stays at the original configuration. -/
open MeasureTheory BothTurns
noncomputable section
namespace AfterStep
set_option maxHeartbeats 1200000

variable {X G : Type*} [Group X] [MeasurableSpace G]

def spin (ρ : Measure G) (T : G → X) (f : X → ℝ) (x : X) :=
  ∫ t, f ((T t)⁻¹*x) ∂ρ

theorem spin_fixed [Group G] [MeasurableMul G] (ρ : Measure G) [ρ.IsMulLeftInvariant]
    (T : G → X) (mulT : ∀ a b, T (a*b) = T a * T b) (f : X → ℝ) (a : G) (x : X) :
    spin ρ T f (T a*x) = spin ρ T f x := by
  unfold spin
  rw [← integral_mul_left_eq_self (μ:=ρ) (fun t => f ((T t)⁻¹*(T a*x))) a]
  apply integral_congr_ae
  filter_upwards with t
  rw [mulT,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem spin_commute (ρ : Measure G) (T : G → X) (f : X → ℝ) (h : X)
    (comm : ∀ t, h * T t = T t * h) (fixed : ∀ y, f (h*y) = f y) (x : X) :
    spin ρ T f (h*x) = spin ρ T f x := by
  unfold spin
  apply integral_congr_ae
  filter_upwards with t
  have e : (T t)⁻¹ * h = h * (T t)⁻¹ :=
    (Commute.inv_left (show Commute (T t) h from (comm t).symm)).eq
  rw [← mul_assoc,e,mul_assoc,fixed]

variable [TopologicalSpace X] [IsTopologicalGroup X]
    [TopologicalSpace G] [CompactSpace G] [BorelSpace G]

theorem spin_cont [FirstCountableTopology X] [LocallyCompactSpace X]
    (ρ : Measure G) [IsProbabilityMeasure ρ] (T : G → X) (ct : Continuous T)
    {f : X → ℝ} (cf : Continuous f) : Continuous (spin ρ T f) := by
  have t : Continuous (Function.uncurry (fun x t => f ((T t)⁻¹*x))) := by
    unfold Function.uncurry
    fun_prop
  unfold spin
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ:=ρ) t isCompact_univ)

private theorem spin_square (ρ : Measure G) [IsProbabilityMeasure ρ]
    {u : G → ℝ} (cu : Continuous u) :
    (∫ t, u t ∂ρ)^2 ≤ ∫ t, (u t)^2 ∂ρ := by
  let m := ∫ t, u t ∂ρ
  have i : Integrable (fun t => 2*m*u t) ρ := (int ρ cu).const_mul _
  have j : Integrable (fun _ : G => m^2) ρ := integrable_const _
  have h : (∫ t, 2*m*u t - m^2 ∂ρ) ≤ ∫ t, (u t)^2 ∂ρ := by
    apply integral_mono (i.sub j) (int ρ (cu.pow 2))
    intro t
    change 2*m*u t - m^2 ≤ (u t)^2
    linarith only [sq_nonneg (u t - m)]
  rw [integral_sub i j,integral_const_mul,integral_const] at h
  simp only [probReal_univ,one_smul] at h
  unfold m at h
  linarith only [h]

theorem spin_bound [CompactSpace X] [T2Space X] [SecondCountableTopology X] [T2Space G]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology G]
    (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure G) [IsProbabilityMeasure ρ]
    (T : G → X) (ct : Continuous T) {w f : X → ℝ}
    (cw : Continuous w) (wp : ∀ x, 0 < w x) (cf : Continuous f) {b : ℝ}
    (bound : ∀ g : G, (∫ x, w x * (f x - f ((T g)⁻¹*x))^2 ∂μ) ≤ b) :
    (∫ x, w x * (f x - spin ρ T f x)^2 ∂μ) ≤ b := by
  let D := fun (x : X) (t : G) => w x * (f x - f ((T t)⁻¹*x))^2
  have cd : Continuous (Function.uncurry D) := by unfold Function.uncurry D; fun_prop
  have cr : Continuous (Function.uncurry (fun t x => D x t)) := by
    unfold Function.uncurry D
    fun_prop
  have ci : Continuous (fun x => ∫ t, D x t ∂ρ) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ:=ρ) cd isCompact_univ
  have cj : Continuous (fun t => ∫ x, D x t ∂μ) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ:=μ) cr isCompact_univ
  have cl : Continuous (fun x => w x * (f x - spin ρ T f x)^2) :=
    cw.mul ((cf.sub (spin_cont ρ T ct cf)).pow 2)
  have point (x : X) : w x * (f x - spin ρ T f x)^2 ≤ ∫ t, D x t ∂ρ := by
    have c : Continuous (fun t => f ((T t)⁻¹*x)) := by fun_prop
    have u := spin_square ρ (u:=fun t => f x - f ((T t)⁻¹*x)) (continuous_const.sub c)
    rw [integral_sub (integrable_const _) (int ρ c),integral_const] at u
    simp only [probReal_univ,one_smul] at u
    unfold D
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left u (wp x).le
  refine (integral_mono (int μ cl) (int μ ci) point).trans ?_
  rw [integral_integral_swap (f:=D) (int (μ.prod ρ) cd)]
  exact (integral_mono (int ρ cj) (integrable_const b) bound).trans_eq (by simp)

#print axioms spin_cont
#print axioms spin_fixed
#print axioms spin_commute
#print axioms spin_bound
end AfterStep
