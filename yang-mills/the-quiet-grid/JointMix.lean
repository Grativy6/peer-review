import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Product conditioning costs the square root of the number of readouts.
The coordinates can depend on the same environment. Only conditional
independence is used. All densities are with respect to probability laws. -/
open Real MeasureTheory Finset
noncomputable section
namespace JointMix
variable {X Y I : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

theorem reciprocal {p : X → ℝ} (cp : Continuous p) (pos : ∀ x, 0 < p x)
    (unit : (∫ x, p x ∂ν) = 1) {η : ℝ} (close : ∀ x, |p x-1| ≤ η) :
    (1-η^2)*(∫ x, (p x)⁻¹ ∂ν) ≤ 1 := by
  have inv := cp.inv₀ (fun x => (pos x).ne')
  have ok : ∀ f : X → ℝ, Continuous f → Integrable f ν :=
    fun _ c => c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : (∫ x, (1-η^2)*(p x)⁻¹ ∂ν) ≤ ∫ x, 2-p x ∂ν := by
    apply integral_mono (ok _ (continuous_const.mul inv)) (ok _ (continuous_const.sub cp))
    intro x
    change (1-η^2)*(p x)⁻¹ ≤ 2-p x
    rw [← div_eq_mul_inv,div_le_iff₀ (pos x)]
    have s := pow_le_pow_left₀ (abs_nonneg _) (close x) 2
    rw [sq_abs] at s
    linarith only [s]
  rw [integral_const_mul, integral_sub (integrable_const _) (ok _ cp),unit,integral_const] at h
  norm_num at h
  exact h

variable [Fintype I]
theorem joint (p : I → X → ℝ) (cp : ∀ i, Continuous (p i)) (pos : ∀ i x, 0 < p i x)
    (unit : ∀ i, (∫ x, p i x ∂ν) = 1)
    {η : ℝ} (h0 : 0 ≤ η) (hu : η ≤ 1) (close : ∀ i x, |p i x - 1| ≤ η) :
    (1-η^2)^Fintype.card I *
      (∫ x : I → X, (∏ i, p i (x i))⁻¹ ∂Measure.pi (fun _ : I => ν)) ≤ 1 := by
  have j := integral_fintype_prod_eq_prod
    (μ:=fun _ : I => ν) (fun i x => (p i x)⁻¹)
  simp only [Finset.prod_inv_distrib] at j
  rw [j]
  have h : (1-η^2)^Fintype.card I = ∏ _ : I, (1-η^2) := by simp
  rw [h,← Finset.prod_mul_distrib]
  apply prod_le_one₀
  · intro i _
    exact mul_nonneg (by nlinarith)
      (integral_nonneg fun x => inv_nonneg.mpr (pos i x).le)
  · exact fun i _ => reciprocal ν (cp i) (pos i) (unit i) (close i)

theorem budget {η : ℝ} (h : 0 ≤ η) (hu : η ≤ 1) (j : ℕ) :
    0 ≤ (1-η^2)^j ∧ 1-(1-η^2)^j ≤ j*η^2 := by
  refine ⟨pow_nonneg (by nlinarith) _,?_⟩
  have u := one_add_mul_le_pow (by nlinarith : -2 ≤ -(η^2)) j
  rw [← sub_eq_add_neg] at u
  linarith only [u]

theorem scalar {p : ℝ} (hp : 0 < p) (f g α c : ℝ) :
    2*α*(p*(g*f))-2*α*c*(g*f) ≤
      α^2*(p*f^2)+(p-2*c+c^2*p⁻¹)*g^2 := by
  apply le_of_mul_le_mul_left _ hp
  have h : p*(c^2*p⁻¹*g^2)=c^2*g^2 := by field_simp
  linarith only [h,sq_nonneg (p*α*f-(p-c)*g)]

variable [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] (μ : Measure Y) [IsProbabilityMeasure μ]

/-- The test g has mean zero on the environment. Normalize the signal f to
unit second moment in its actual marginal, not the uniform reference. -/
theorem correlation (p : Y × X → ℝ) (cp : Continuous p) (pos : ∀ z, 0 < p z)
    (unit : ∀ y, (∫ x, p (y,x) ∂ν) = 1) (c : ℝ) (hc : 0 ≤ c)
    (cost : ∀ y, c*(∫ x, (p (y,x))⁻¹ ∂ν) ≤ 1)
    (f : X → ℝ) (cf : Continuous f) (g : Y → ℝ) (cg : Continuous g)
    (nf : (∫ z, p z*(f z.2)^2 ∂μ.prod ν) = 1)
    (ng : (∫ y, g y ∂μ) = 0) :
    (∫ z, p z*(g z.1*f z.2) ∂μ.prod ν)^2 ≤ (1-c)*(∫ y, (g y)^2 ∂μ) := by
  let α := ∫ z, p z*(g z.1*f z.2) ∂μ.prod ν
  let w := fun z => p z-2*c+c^2*(p z)⁻¹
  have cw : Continuous w := (cp.sub continuous_const).add
    (continuous_const.mul (cp.inv₀ (fun z => (pos z).ne')))
  have ok : ∀ r : Y × X → ℝ, Continuous r → Integrable r (μ.prod ν) :=
    fun _ cr => cr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bound (y : Y) : (∫ x, w (y,x) ∂ν) ≤ 1-c := by
    have a : Continuous (fun x => p (y,x)) := by fun_prop
    have i := a.integrable_of_hasCompactSupport (μ:=ν) (HasCompactSupport.of_compactSpace _)
    have j := (a.inv₀ (fun x => (pos _).ne')).integrable_of_hasCompactSupport
      (μ:=ν) (HasCompactSupport.of_compactSpace _)
    have a1 : Integrable (fun x => p (y,x)-2*c) ν := i.sub (integrable_const _)
    have a2 : Integrable (fun x => c^2*(p (y,x))⁻¹) ν := j.const_mul _
    unfold w
    rw [integral_add a1 a2,
      integral_sub i (integrable_const _),integral_const_mul (c^2),unit,integral_const,
      probReal_univ,one_smul]
    linarith only [mul_le_mul_of_nonneg_left (cost y) hc]
  have cfub := ok (fun z => w z*(g z.1)^2) (by fun_prop)
  have b : (∫ z, w z*(g z.1)^2 ∂μ.prod ν) ≤ (1-c)*(∫ y, (g y)^2 ∂μ) := by
    rw [integral_prod _ cfub,← integral_const_mul]
    apply integral_mono cfub.integral_prod_left
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
    intro y
    change (∫ x, w (y,x)*(g y)^2 ∂ν) ≤ (1-c)*(g y)^2
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (bound y) (sq_nonneg _)
  have t : (∫ z, 2*α*(p z*(g z.1*f z.2))-2*α*c*(g z.1*f z.2) ∂μ.prod ν)
      ≤ ∫ z, α^2*(p z*(f z.2)^2)+w z*(g z.1)^2 ∂μ.prod ν :=
    integral_mono (ok _ (by fun_prop)) (ok _ (by fun_prop))
      (fun z => scalar (pos z) (f z.2) (g z.1) α c)
  rw [integral_sub (ok _ (by fun_prop)) (ok _ (by fun_prop)),integral_add
    (ok _ (by fun_prop)) cfub,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_prod_mul g f,ng,nf,zero_mul,mul_zero,sub_zero,mul_one] at t
  change 2*α*α ≤ α^2 + _ at t
  change α^2 ≤ _
  linarith only [t,b]

#print axioms reciprocal
#print axioms joint
#print axioms budget
#print axioms scalar
#print axioms correlation
end JointMix

