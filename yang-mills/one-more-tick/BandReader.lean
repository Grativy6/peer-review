import WilsonBridge
/-!
Every slow state at once. The first bound is for states with small
one-step loss. The second has no loss except truncation on an image.
-/
open MeasureTheory Module YM.Blocking YM.PhysicalTime YM.OperatorForm YM.Transfer Set YM.Wilson
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace ProbeBridge
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : V →L[ℂ] V) (D : V →ₗ.[ℂ] V) (Ω : V) (L : Submodule ℂ V)

theorem symm_norm {a : ℝ} (ha : 0 < a) (phys : VacuumHamiltonian S a Ω D) :
    (∀ u w, inner ℂ (S u) w = inner ℂ u (S w)) ∧ ∀ v, ‖S v‖ ≤ ‖v‖ := by
  obtain ⟨sa,nn,_,_,step,_,_⟩ := phys
  obtain ⟨law,gen⟩ := heat_laws D sa nn
  rw [← step]
  exact ⟨symmetric_of_generator law D sa gen a ha.le,
    contractive_of_generator law D sa gen nn a ha.le⟩

variable [FiniteDimensional ℂ L]

omit [CompleteSpace V] in
/-- No coefficient choice is privileged. The bound applies to every
input, not just the eigenvector of largest eigenvalue. -/
theorem capture_image
    (sym : ∀ u w, inner ℂ (S u) w = inner ℂ u (S w))
    {ε : ℝ} (he : 0 ≤ ε) (tail : ∀ y ∈ Lᗮ, ‖S y‖ ≤ ε * ‖y‖) (w : V) :
    ‖S w - L.starProjection (S w)‖ ≤ ε * ‖w‖ := by
  let y := S w - L.starProjection (S w)
  have h : y ∈ Lᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have o := Submodule.inner_right_of_mem_orthogonal (L.starProjection_apply_mem (S w)) h
  have eq : inner ℂ (S w) y = inner ℂ y y := by
    have e : inner ℂ y y = inner ℂ (S w) y - inner ℂ (L.starProjection (S w)) y :=
      inner_sub_left _ _ _
    rw [e,o,sub_zero]
  have b := (Complex.re_le_norm (inner ℂ w (S y))).trans ((norm_inner_le_norm w (S y)).trans
    (mul_le_mul_of_nonneg_left (tail y h) (norm_nonneg w)))
  have hy2 : (inner ℂ y y).re = ‖y‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
  rw [← sym,eq,hy2] at b
  change ‖y‖ ≤ ε * ‖w‖
  by_cases hy : ‖y‖ = 0
  · rw [hy]; exact mul_nonneg he (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy))
  linarith only [b]

theorem capture_mean {a ε E : ℝ} (ha : 0 < a) (phys : VacuumHamiltonian S a Ω D)
    (he : 0 ≤ ε) (tail : ∀ y ∈ Lᗮ, ‖S y‖ ≤ ε * ‖y‖)
    (v : V) (h : transferForm a S v ≤ E*‖v‖^2) :
    (1-a*E-ε)*‖v‖ ≤ ‖L.starProjection v‖ := by
  obtain ⟨sym,con⟩ := symm_norm S D Ω ha phys
  let x := L.starProjection v
  let y := v-x
  have hx : x ∈ L := L.starProjection_apply_mem _
  have hy : y ∈ Lᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hy' : ‖y‖ ≤ ‖v‖ := by
    have o := Submodule.inner_right_of_mem_orthogonal hx hy
    have eq : x+y=v := add_sub_cancel _ _
    have b := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y o
    rw [eq] at b
    nlinarith [norm_nonneg v,sq_nonneg ‖x‖]
  have a1 := (Complex.re_le_norm (inner ℂ x (S v))).trans
    ((norm_inner_le_norm x (S v)).trans (mul_le_mul_of_nonneg_left (con v) (norm_nonneg _)))
  have a2 := (Complex.re_le_norm (inner ℂ (S y) v)).trans
    ((norm_inner_le_norm (S y) v).trans (mul_le_mul_of_nonneg_right
      ((tail y hy).trans (mul_le_mul_of_nonneg_left hy' he)) (norm_nonneg _)))
  have eq : (inner ℂ v (S v)).re =
      (inner ℂ x (S v)).re + (inner ℂ (S y) v).re := by
    rw [sym y v,← Complex.add_re,← inner_add_left,show x+y=v from add_sub_cancel _ _]
  have id : (inner ℂ v v).re = ‖v‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [transferForm,inner_sub_right,Complex.sub_re,id,div_le_iff₀ ha] at h
  change _ ≤ ‖x‖
  by_cases z : ‖v‖ = 0
  · rw [z,mul_zero];exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg v) (Ne.symm z))
  linarith only [h,a1,a2,eq]

omit [FiniteDimensional ℂ L] in
theorem necessary_rate {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (phys : VacuumHamiltonian S a Ω D) (lower : m ≤ sInf (positiveEnergies D)) :
    ∀ x ∈ L, inner ℂ Ω x = 0 → normalizedGap a m * ‖x‖^2 ≤ transferForm a S x := by
  have b := (physical_discarded_bound S a Ω D phys hm lower).1
  obtain ⟨sa,nn,_,_,step,ker,_⟩ := phys
  obtain ⟨law,gen⟩ := heat_laws D sa nn
  intro x _ hx
  rw [← step]
  exact centered_step_of_spectrum law D sa gen nn ha Ω ker m hm b x hx

#print axioms symm_norm
#print axioms capture_image
#print axioms capture_mean
#print axioms necessary_rate
end ProbeBridge

