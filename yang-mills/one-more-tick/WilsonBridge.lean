import WilsonSectorSpectral
import PositiveCompression

/-!
Independent client of revision 146 of Shabir, Gunara and Faizal.
Imports the actual VacuumHamiltonian, transferForm, physical_discarded_bound
and spectral conversion. The interface and half-step argument use their
semigroup development. No modification of the release or its hypotheses.
-/
open MeasureTheory Module YM.Blocking YM.PhysicalTime YM.OperatorForm YM.Transfer Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace ProbeBridge
open YM.Wilson
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : V →L[ℂ] V) (D : V →ₗ.[ℂ] V) (Ω : V) (L : Submodule ℂ V)

/-- Positivity at the step follows from the given Hamiltonian. -/
theorem positive_of_physical {a : ℝ} (ha : 0 < a) (phys : VacuumHamiltonian S a Ω D) :
    ∀ u : V, 0 ≤ (inner ℂ u (S u)).re := by
  obtain ⟨sa,nn,_,_,step,_,_⟩ := phys
  obtain ⟨law,gen⟩ := heat_laws D sa nn
  have ht : 0 ≤ a/2 := by positivity
  have symm := symmetric_of_generator law D sa gen (a/2) ht
  intro u
  have h := law.add_apply (a/2) ht (a/2) ht u
  rw [add_halves,step] at h
  rw [h,← symm]
  exact (sq_nonneg _).trans_eq (norm_sq_eq_re_inner (𝕜 := ℂ) (heatFlow D sa nn (a/2) u))

theorem form_of_cap [FiniteDimensional ℂ L] (p : V) (hp : p ∈ L)
    {a m μ ε : ℝ} (ha : 0 < a)
    (phys : VacuumHamiltonian S a Ω D)
    (pm : 0 < μ)
    (budget : ε^2 ≤ Real.exp (-(a*m)) * (Real.exp (-(a*m))-μ))
    (tail : ∀ y ∈ Lᗮ, ‖S y‖ ≤ ε * ‖y‖)
    (low : ∀ x ∈ L, inner ℂ p x = 0 → (inner ℂ x (S x)).re ≤ μ * ‖x‖^2) :
    ∀ u : V, inner ℂ p u = 0 → (1-Real.exp (-(a*m)))/a*‖u‖^2 ≤ transferForm a S u := by
  have pos := positive_of_physical S D Ω ha phys
  obtain ⟨sa,nn,_,_,step,_,_⟩ := phys
  obtain ⟨law,gen⟩ := heat_laws D sa nn
  have sym : ∀ v w, inner ℂ (S v) w = inner ℂ v (S w) := by
    rw [← step]
    exact symmetric_of_generator law D sa gen a ha.le
  let t := Real.exp (-(a*m))
  have tp : 0 < t := Real.exp_pos _
  intro u hu
  let x := L.starProjection u
  let y := u-x
  have hx : x ∈ L := L.starProjection_apply_mem _
  have hy : y ∈ Lᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have add : x+y=u := add_sub_cancel _ _
  have orth := Submodule.inner_right_of_mem_orthogonal hx hy
  have center : inner ℂ p x = 0 := by
    have e := Submodule.inner_right_of_mem_orthogonal hp hy
    rw [← add,inner_add_right,e,add_zero] at hu
    exact hu
  have bd := PositiveCompression.bound S sym pos u x y add orth pm tp
    (low x hx center) (tail y hy) budget
  have id : (inner ℂ u u).re = ‖u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  change (1-t)/a*‖u‖^2 ≤ _
  rw [transferForm, inner_sub_right,Complex.sub_re,id,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (by linarith only [bd]) ha.le)

theorem spectral_of_centered {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (phys : VacuumHamiltonian S a Ω D) (ne : (positiveEnergies D).Nonempty)
    (rate : ∀ u : V, inner ℂ Ω u = 0 → (1-Real.exp (-(a*m)))/a*‖u‖^2 ≤ transferForm a S u) :
    m ≤ sInf (positiveEnergies D) ∧ finitePhysicalBounds D Ω m := by
  have phys0 := phys
  obtain ⟨sa,nn,_,_,step,ker,_⟩ := phys
  obtain ⟨law,gen⟩ := heat_laws D sa nn
  let t := Real.exp (-(a*m))
  have tp : 0 < t := Real.exp_pos _
  have tu : t < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha hm))
  let r := (1-t)/a
  have rp : 0 < r := div_pos (sub_pos.mpr tu) ha
  have vac := fixed_of_mem_kernel law D gen
    (show Ω ∈ D.ker by rw [ker]; exact Submodule.mem_span_singleton_self _) a ha.le
  rw [← step] at rate
  have h := (kernel_and_bound_of_step law D sa gen nn ha Ω vac rp rate).2
  have ar : a*r = 1-t := by unfold r; field_simp
  have hb := (transfer_gap_conversion law D sa gen nn ha).2 r
    (mul_pos ha rp) (by linarith only [ar,tp]) h
  have exactRate : -Real.log (1-a*r) / a = m := by
    rw [ar,sub_sub_cancel,show t = Real.exp (-(a*m)) from rfl,Real.log_exp,neg_neg]
    field_simp
  rw [exactRate] at hb
  have sep := (lowerBound_iff_spectral_separation D sa nn _).mpr hb
  have lower : m ≤ sInf (positiveEnergies D) := le_csInf ne (fun _ hx => sep hx)
  exact ⟨lower,physical_discarded_bound S a Ω D phys0 hm lower⟩

/-- A relative spectral test for any retained space containing the vacuum.
For target τ = exp(-am), a retained Rayleigh cap μ and tail bound ε
suffice if μ ≤ τ-ε²/τ. -/
theorem spectral_of_cap [FiniteDimensional ℂ L] (hΩ : Ω ∈ L)
    {a m μ ε : ℝ} (ha : 0 < a) (hm : 0 < m)
    (phys : VacuumHamiltonian S a Ω D) (ne : (positiveEnergies D).Nonempty)
    (pm : 0 < μ)
    (budget : ε^2 ≤ Real.exp (-(a*m)) * (Real.exp (-(a*m))-μ))
    (tail : ∀ y ∈ Lᗮ, ‖S y‖ ≤ ε * ‖y‖)
    (low : ∀ x ∈ L, inner ℂ Ω x = 0 → (inner ℂ x (S x)).re ≤ μ * ‖x‖^2) :
    m ≤ sInf (positiveEnergies D) ∧ finitePhysicalBounds D Ω m := by
  exact spectral_of_centered S D Ω ha hm phys ne
    (form_of_cap S D Ω L Ω hΩ ha phys pm budget tail low)

/-- Same step size and tail allowance as the paper, asking for m on
the retained compression instead of 2m. The conclusion is unchanged. -/
theorem spectral_of_one_rate [FiniteDimensional ℂ L] (hΩ : Ω ∈ L)
    {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (hs : a*m ≤ 1/2)
    (phys : VacuumHamiltonian S a Ω D) (ne : (positiveEnergies D).Nonempty)
    (tail : ∀ y ∈ Lᗮ, ‖S y‖ ≤ a*m/2 * ‖y‖)
    (low : ∀ x ∈ L, inner ℂ Ω x = 0 → m * ‖x‖^2 ≤ transferForm a S x) :
    m ≤ sInf (positiveEnergies D) ∧ finitePhysicalBounds D Ω m := by
  apply spectral_of_cap S D Ω L hΩ ha hm phys ne (by linarith : 0 < 1-a*m)
    (PositiveCompression.step_budget (mul_pos ha hm).le hs) tail
  intro x hx h
  have t := low x hx h
  have id : (inner ℂ x x).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [transferForm,inner_sub_right,Complex.sub_re,id,le_div_iff₀ ha] at t
  linarith only [t]

#print axioms form_of_cap
#print axioms spectral_of_centered
#print axioms positive_of_physical
#print axioms spectral_of_cap
#print axioms spectral_of_one_rate
end ProbeBridge

