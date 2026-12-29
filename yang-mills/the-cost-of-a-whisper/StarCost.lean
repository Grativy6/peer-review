import LoopBudget
/-!
Unlike a product estimate, the next batch of variables may depend
on the ones already revealed. Both costs use the same density.
-/
open MeasureTheory Real
noncomputable section
namespace StarCost
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] (μ : Measure X)
    (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : X → ℝ) (q : X × Y → ℝ) (cp : Continuous p) (cq : Continuous q)
    (pp : ∀ x, 0 < p x) (pq : ∀ z, 0 < q z)
    (unit : ∀ x, (∫ y, q (x,y) ∂ν) = 1) {δ : ℝ} (close : ∀ z, |q z - 1| ≤ δ)

include cp cq pp pq unit close in
theorem inverse_step :
    (1-δ^2)*(∫ z, (p z.1 * q z)⁻¹ ∂μ.prod ν) ≤ ∫ x, (p x)⁻¹ ∂μ := by
  have f : Continuous (fun z : X × Y => (p z.1 * q z)⁻¹) :=
    ((cp.comp continuous_fst).mul cq).inv₀ (fun z => (mul_pos (pp z.1) (pq z)).ne')
  have h := f.integrable_of_hasCompactSupport (μ:=μ.prod ν) (HasCompactSupport.of_compactSpace _)
  have g := (cp.inv₀ (fun x => (pp x).ne')).integrable_of_hasCompactSupport
    (μ:=μ) (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ h,← integral_const_mul]
  apply integral_mono (h.integral_prod_left.const_mul _) g
  intro x
  change (1-δ^2)*(∫ y, (p x*q (x,y))⁻¹ ∂ν) ≤ (p x)⁻¹
  have j := JointMix.reciprocal ν (cq.comp (continuous_const.prodMk continuous_id))
    (fun y => pq (x,y)) (unit x) (fun y => close (x,y))
  simp only [Function.comp_apply,id_eq] at j
  simp_rw [mul_inv]
  rw [integral_const_mul,mul_left_comm]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (pp x).le) j

include cq unit close in
omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [SecondCountableTopology Y] in
theorem second_at (x : X) : (∫ y, q (x,y)^2 ∂ν) ≤ 1+δ^2 := by
  have c : Continuous (fun y => q (x,y)) := cq.comp (continuous_const.prodMk continuous_id)
  have b : Integrable (fun y => q (x,y)^2) ν :=
    (c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i := c.integrable_of_hasCompactSupport (μ:=ν) (HasCompactSupport.of_compactSpace _)
  have h : (∫ y, q (x,y)^2 ∂ν) ≤ ∫ y, 2*q (x,y)+(δ^2-1) ∂ν := by
    apply integral_mono b ((i.const_mul _).add (integrable_const _))
    intro y
    have d := pow_le_pow_left₀ (abs_nonneg _) (close (x,y)) 2
    rw [sq_abs] at d
    change q (x,y)^2 ≤ 2*q (x,y)+(δ^2-1)
    linarith
  rw [integral_add (i.const_mul _) (integrable_const _),integral_const_mul,unit,integral_const,
    probReal_univ,one_smul] at h
  linarith

include cp cq unit close in
theorem second_step :
    (∫ z, (p z.1*q z)^2 ∂μ.prod ν) ≤ (1+δ^2)*(∫ x, (p x)^2 ∂μ) := by
  have f : Continuous (fun z : X × Y => (p z.1*q z)^2) := ((cp.comp continuous_fst).mul cq).pow 2
  have h := f.integrable_of_hasCompactSupport (μ:=μ.prod ν) (HasCompactSupport.of_compactSpace _)
  have g := (cp.pow 2).integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ h,← integral_const_mul]
  apply integral_mono h.integral_prod_left (g.const_mul _)
  intro x
  change (∫ y, (p x*q (x,y))^2 ∂ν) ≤ (1+δ^2)*p x^2
  simp_rw [mul_pow]
  rw [integral_const_mul,mul_comm (1+δ^2)]
  exact mul_le_mul_of_nonneg_left (second_at ν q cq unit close x) (sq_nonneg _)

variable (P : Y × X → ℝ) (cp' : Continuous P) (pos : ∀ z, 0 < P z)
    (unit' : ∀ y, (∫ x, P (y,x) ∂μ) = 1)

include cp' pos unit' in
theorem all_stars (V : ℕ) (h : 0 ≤ δ) (sm : δ ≤ 1)
    (cost : ∀ y : Y, ∃ a : ℕ → ℝ, a 0 ≤ 1 ∧
      (∀ j, j < V → (1-δ^2)*a (j+1) ≤ a j) ∧ a V = ∫ x, (P (y,x))⁻¹ ∂μ)
    (f : X → ℝ) (cf : Continuous f) (g : Y → ℝ) (cg : Continuous g)
    (nf : (∫ z, P z*(f z.2)^2 ∂ν.prod μ) = 1)
    (ng : (∫ y, g y ∂ν) = 0) :
    (∫ z, P z*(g z.1*f z.2) ∂ν.prod μ)^2 ≤ (V:ℝ)*δ^2*(∫ y, (g y)^2 ∂ν) := by
  have b := JointMix.budget h sm V
  have recips (y : Y) : (1-δ^2)^V * (∫ x, (P (y,x))⁻¹ ∂μ) ≤ 1 := by
    obtain ⟨a,base,step,eq⟩ := cost y
    rw [← eq]
    exact LoopBudget.chain a base (by nlinarith) V step
  exact (JointMix.correlation μ ν P cp' pos unit' _ b.1 recips f cf g cg nf ng).trans
    (mul_le_mul_of_nonneg_right b.2 (integral_nonneg fun _ => sq_nonneg _))

#print axioms inverse_step
#print axioms second_at
#print axioms second_step
#print axioms all_stars
end StarCost

