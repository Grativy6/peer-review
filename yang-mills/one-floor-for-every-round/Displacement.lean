import LatePair

/-! The unweighted displacement under a left translation. In the averaging
argument we integrate over inverse turns, so left invariance suffices. -/
open MeasureTheory YM.Wilson BothTurns
noncomputable section
namespace SiteFloor

variable {X : Type*} [Group X] [TopologicalSpace X] [MeasurableSpace X]
    (ν : Measure X) (F : C(X,ℂ))

def distMove (h : X) := Real.sqrt (∫ x, ‖F x - F (h*x)‖^2 ∂ν)

theorem dist_one : distMove ν F 1 = 0 := by
  simp [distMove]

theorem dist_sq (h : X) :
    distMove ν F h ^ 2 = ∫ x, ‖F x - F (h*x)‖^2 ∂ν :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

variable [IsTopologicalGroup X] [CompactSpace X] [BorelSpace X]
    [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem dist_mul (g h : X) :
    distMove ν F (g*h) ≤ distMove ν F g + distMove ν F h := by
  let J := ContinuousMap.toLp (E:=ℂ) 2 ν ℂ
  let U : X → C(X,ℂ) := fun k => ⟨fun x => F (k*x), by fun_prop⟩
  have norm_eq (A B : C(X,ℂ)) :
      Real.sqrt (∫ x, ‖A x - B x‖^2 ∂ν) = ‖J A - J B‖ := by
    change Real.sqrt (∫ x, ‖(A-B) x‖^2 ∂ν) = _
    rw [← continuous_L2_norm_sq ν,Real.sqrt_sq (norm_nonneg _),map_sub]
  have shift : ‖J (U h) - J (U (g*h))‖ = distMove ν F g := by
    rw [← norm_eq]
    change Real.sqrt (∫ x, ‖F (h*x) - F ((g*h)*x)‖^2 ∂ν) = _
    simp only [mul_assoc]
    exact congrArg Real.sqrt
      (integral_mul_left_eq_self (μ:=ν) (fun y => ‖F y - F (g*y)‖^2) h)
  have step (k) : distMove ν F k = ‖J F - J (U k)‖ := norm_eq F (U k)
  rw [step (g*h),add_comm,step h,← shift]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

variable [T2Space X] [SecondCountableTopology X]

theorem dist_lower {b : ℝ} (hb : ∀ c : ℂ, b ≤ ∫ x, ‖F x - c‖^2 ∂ν) :
    ∃ h, b ≤ distMove ν F h ^ 2 := by
  let d := fun (x y : X) => ‖F x - F (y⁻¹*x)‖^2
  let e := fun (x y : X) => ‖F x - F (y⁻¹)‖^2
  have cd : Continuous (Function.uncurry d) := by unfold Function.uncurry d; fun_prop
  have ce : Continuous (Function.uncurry e) := by unfold Function.uncurry e; fun_prop
  have cd' : Continuous (Function.uncurry (fun y x => d x y)) := by
    unfold Function.uncurry d
    fun_prop
  have ce' : Continuous (Function.uncurry (fun y x => e x y)) := by
    unfold Function.uncurry e
    fun_prop
  have avg (x : X) : (∫ y, d x y ∂ν) = ∫ y, e x y ∂ν := by
    rw [← integral_mul_left_eq_self (μ:=ν) (d x) x]
    simp [d,e,mul_inv_rev,mul_assoc]
  let D := fun y => ∫ x, d x y ∂ν
  have cD : Continuous D := by
    unfold D
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ:=ν) cd' isCompact_univ
  have cE : Continuous (fun y => ∫ x, e x y ∂ν) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ:=ν) ce' isCompact_univ
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cD.continuousOn
  refine ⟨y⁻¹,?_⟩
  rw [dist_sq]
  change b ≤ D y
  calc
    b = ∫ _ : X, b ∂ν := by simp
    _ ≤ ∫ z, ∫ x, e x z ∂ν ∂ν :=
      integral_mono (integrable_const b) (int ν cE) (fun z => hb (F (z⁻¹)))
    _ = ∫ x, ∫ z, e x z ∂ν ∂ν := (integral_integral_swap (f:=e) (int (ν.prod ν) ce)).symm
    _ = ∫ x, ∫ z, d x z ∂ν ∂ν := by simp_rw [avg]
    _ = ∫ z, D z ∂ν := integral_integral_swap (f:=d) (int (ν.prod ν) cd)
    _ ≤ ∫ _ : X, D y ∂ν := integral_mono (int ν cD) (integrable_const _) (fun z => hy (Set.mem_univ z))
    _ = D y := by simp

#print axioms dist_one
#print axioms dist_sq
#print axioms dist_mul
#print axioms dist_lower
end SiteFloor
