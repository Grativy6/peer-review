import Displacement
/-! A four-point replacement controls the sum of squared link costs. -/
open MeasureTheory BothTurns
noncomputable section
namespace SiteFloor
set_option maxHeartbeats 950000

theorem quad (a b c d : ℂ) :
    ‖c-a‖^2+‖d-b‖^2 ≤ ‖c-b‖^2+‖d-a‖^2+‖b-a‖^2+‖d-c‖^2 := by
  have h := sq_nonneg ‖a-b+c-d‖
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.add_re,Complex.sub_im,Complex.add_im] at h ⊢
  linarith only [h]

variable {X : Type*} [Group X] [TopologicalSpace X] [MeasurableSpace X]
    [IsTopologicalGroup X] [CompactSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (F : C(X,ℂ))

theorem square (a b h : X) :
    distMove ν F a ^ 2 + distMove ν F (b*h)^2 ≤
      distMove ν F b ^ 2 + distMove ν F (a*h)^2 +
      distMove ν F (a*b⁻¹)^2 + distMove ν F h^2 := by
  let Q := fun k l x : X => ‖F (k*x) - F (l*x)‖^2
  have ii (k l) : Integrable (Q k l) ν := int ν (by unfold Q; fun_prop)
  have e (k l) : (∫ x, Q k l x ∂ν) = distMove ν F (l*k⁻¹)^2 := by
    rw [dist_sq,← integral_mul_left_eq_self (μ:=ν) (Q k l) k⁻¹]
    simp only [Q,mul_inv_cancel_left,mul_assoc]
  have rg (x) := quad (F (a*x)) (F (b*x)) (F (1*x)) (F (h⁻¹*x))
  have t : (∫ x, Q 1 a x + Q h⁻¹ b x ∂ν) ≤
      ∫ x, Q 1 b x + Q h⁻¹ a x + Q b a x + Q h⁻¹ 1 x ∂ν :=
    integral_mono ((ii _ _).add (ii _ _)) ((((ii _ _).add (ii _ _)).add (ii _ _)).add (ii _ _)) rg
  have i1 : Integrable (fun x => Q 1 b x + Q h⁻¹ a x) ν := (ii _ _).add (ii _ _)
  have i2 : Integrable (fun x => Q 1 b x + Q h⁻¹ a x + Q b a x) ν := i1.add (ii _ _)
  rw [integral_add (ii _ _) (ii _ _),integral_add i2 (ii _ _),integral_add i1 (ii _ _),
    integral_add (ii _ _) (ii _ _)] at t
  simpa only [e,inv_one,mul_one,inv_inv,one_mul] using t

variable [T2Space X] [SecondCountableTopology X]

omit [IsProbabilityMeasure ν] in
theorem cost_continuous : Continuous (fun k => distMove ν F k ^ 2) := by
  simp_rw [dist_sq]
  have c : Continuous (Function.uncurry (fun k x => ‖F x - F (k*x)‖^2)) := by
    unfold Function.uncurry; fun_prop
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ:=ν) c isCompact_univ)

theorem add_link {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (u : G → X) (cu : Continuous u) (mu : ∀ g h, u (g*h) = u g * u h)
    (x : X) (comm : ∀ g, x * u g = u g * x)
    {b : ℝ} (bound : ∀ g, distMove ν F (u g)^2 ≤ b) (g : G) :
    distMove ν F (x*u g)^2 ≤ distMove ν F x^2 + 2*b := by
  have c : Continuous (fun y => distMove ν F (x*u y)^2) :=
    (cost_continuous ν F).comp (continuous_const.mul cu)
  obtain ⟨y,_,best⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.continuousOn
  have m : distMove ν F (x*u (g*y))^2 ≤ distMove ν F (x*u y)^2 := best (Set.mem_univ _)
  rw [mu,← mul_assoc] at m
  have s := square ν F (x*u g) x (u y)
  rw [show (x*u g)*x⁻¹ = u g by rw [comm,mul_inv_cancel_right]] at s
  linarith only [s,m,bound g,bound y]

#print axioms quad
#print axioms square
#print axioms cost_continuous
#print axioms add_link
end SiteFloor
