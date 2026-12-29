import TorusProbes
import RetainedTrial

/-! The trial need not be the true vacuum. The raw matrix elements
in this test use the same physical setup as RetainedWilson.lean in revision
146 by Shabir, Gunara and Faizal and do not require the vacuum or top
normalizer. We use the release's trial_to_center and retained_of_raw. -/
open MeasureTheory Module YM.Blocking YM.PhysicalTime YM.OperatorForm YM.Transfer Set YM.Wilson
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace ProbeBridge
section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : V →L[ℂ] V) (D : V →ₗ.[ℂ] V) (Ω p : V) (L : Submodule ℂ V)

theorem trial_one [FiniteDimensional ℂ L] (hp : p ∈ L) (unit : ‖Ω‖ = 1)
    {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (small : a*m ≤ 1/2)
    (phys : VacuumHamiltonian S a Ω D) (ne : (positiveEnergies D).Nonempty)
    (tail : ∀ y ∈ Lᗮ, ‖S y‖ ≤ a*m/2 * ‖y‖)
    (low : ∀ x ∈ L, inner ℂ p x = 0 → m*‖x‖^2 ≤ transferForm a S x) :
    inner ℂ p Ω ≠ 0 ∧ m ≤ sInf (positiveEnergies D) ∧ finitePhysicalBounds D Ω m := by
  have cap : ∀ x ∈ L, inner ℂ p x = 0 → (inner ℂ x (S x)).re ≤ (1-a*m)*‖x‖^2 := by
    intro x hx h
    have s := low x hx h
    have id : (inner ℂ x x).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    rw [transferForm,inner_sub_right,Complex.sub_re,id,le_div_iff₀ ha] at s
    linarith only [s]
  have trial := form_of_cap S D Ω L p hp ha phys (by linarith : 0 < 1-a*m)
    (PositiveCompression.step_budget (mul_pos ha hm).le small) tail cap
  have sym : IsSelfAdjoint S :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (symm_norm S D Ω ha phys).1
  have fixed : S Ω = Ω := by
    obtain ⟨sa,nn,_,_,eq,ker,_⟩ := phys
    obtain ⟨law,gen⟩ := heat_laws D sa nn
    rw [← eq]
    exact fixed_of_mem_kernel law D gen
      (show Ω ∈ D.ker by rw [ker]; exact Submodule.mem_span_singleton_self _) a ha.le
  have r : 0 < (1-Real.exp (-(a*m)))/a := div_pos
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha hm)))) ha
  obtain ⟨overlap,step⟩ := trial_to_center S Ω p sym unit fixed r trial
  exact ⟨overlap,spectral_of_centered S D Ω ha hm phys ne step⟩
end

section
variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (Γ : I → V →ₗᵢ[ℂ] V) (K : V →L[ℂ] V)
    (red : normalizedSlab K ∘L invariantProjection Γ = invariantProjection Γ ∘L normalizedSlab K)
    (p : fixedSubspace Γ) (L : Submodule ℂ (fixedSubspace Γ))

theorem raw_one (hK : K ≠ 0) (unit : ‖p‖ = 1) {a m : ℝ}
    (ha : 0 < a) (small : a*m ≤ 1/2)
    (raw : ∀ x ∈ L, inner ℂ p x = 0 →
      (inner ℂ x.val (K x.val)).re ≤ (1-a*m)*(inner ℂ p.val (K p.val)).re * ‖x‖^2) :
    ∀ x ∈ L, inner ℂ p x = 0 →
      m*‖x‖^2 ≤ transferForm a (physicalSlab Γ (normalizedSlab K) red) x := by
  have h := retained_of_raw Γ K red p L hK unit (m:=m/2) ha
    (by linarith only [small] : a*(m/2) ≤ 1/2)
  rw [show 2*a*(m/2) = a*m by ring] at h
  have t := h raw
  unfold retainedTest at t
  rwa [show 2*(m/2)=m by ring] at t
end

variable {N : ℕ} [NeZero N] {G W : Type*} [Group G] [Nontrivial G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (π : G →* (W ≃ₗᵢ[ℂ] W)) (hπ : ∀ x : W, Continuous (fun g => π g x))
local notation "E" => TorusEdges N
local notation "ν" => productHaar E μ
local notation "J" => ContinuousMap.toLp 2 ν ℂ
local notation "Γ" => gaugeRep (Prod.fst : E → Torus3 N) (endPoint torusShift) μ

set_option maxHeartbeats 6000000 in
/-- Raw gauge-invariant matrix test on the torus of the archived development.
The reference p and its row space are chosen after the truncation order.
The test itself has no unknown ground state or normalization factor. -/
theorem concrete_trial (faithful : Function.Injective π) (hN : 2 ≤ N)
    {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (reduced : Bool) :
    let B := spatialPotential Prod.fst (endPoint torusShift) π hπ β
      (@torusBase N) torusLoop torusRev (torusOffset N β reduced)
    let K := kernelOperator ν (slabKernel π hπ β B)
    let T := normalizedSlab K
    let V := fixedSubspace Γ
    letI : CompleteSpace V := (fixed_closed Γ).completeSpace_coe
    ∃ (Ω : C(E → G,ℂ)) (mem : J Ω ∈ V)
      (red : T ∘L invariantProjection Γ = invariantProjection Γ ∘L T)
      (H : Lp ℂ 2 ν →ₗ.[ℂ] Lp ℂ 2 ν),
      let ω : V := ⟨J Ω,mem⟩
      let D := partIn V H
      let S := physicalSlab Γ T red
      ‖ω‖ = 1 ∧ (∀ x, 0 < Ω x) ∧
      VacuumHamiltonian T a (J Ω) H ∧ VacuumHamiltonian S a ω D ∧
      (positiveEnergies D).Nonempty ∧
      ∀ m : ℝ, 0 < m → a*m ≤ 1/2 →
        (∃ n : ℕ, Tilt.allowed N β a m n) ∧
        ∀ n : ℕ, Tilt.allowed N β a m n →
        ∀ p : V, ‖p‖ = 1 →
          let L := physicalRows ν Γ p (truncatedSlab π hπ β B n)
          FiniteDimensional ℂ L ∧
          ((∀ x ∈ L, inner ℂ p x = 0 →
            (inner ℂ x.val (K x.val)).re ≤ (1-a*m)*(inner ℂ p.val (K p.val)).re*‖x‖^2) →
            inner ℂ p ω ≠ 0 ∧ m ≤ sInf (positiveEnergies D) ∧ finitePhysicalBounds D ω m) := by
  intro B K T V
  let : CompleteSpace V := (fixed_closed Γ).completeSpace_coe
  obtain ⟨Ω,mem,red,H,unit,pos,full,phys,ne,rows⟩ :=
    torus_wilson_finite_test μ π hπ faithful hN hβ ha reduced
  let ω : V := ⟨J Ω,mem⟩
  let D := partIn V H
  let S := physicalSlab Γ T red
  refine ⟨Ω,mem,red,H,unit,pos,full,phys,ne,?_⟩
  intro m hm hs
  obtain ⟨i,hi⟩ := (rows m hm hs).1
  refine ⟨⟨i,Tilt.at_two hi⟩,?_⟩
  intro n hn p hu L
  have hp : p ∈ L := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have fin : FiniteDimensional ℂ L := physical_rows_finite ν Γ p _
    (truncated_slab_finite π hπ β B n)
  have hk : K ≠ 0 := kernel_operator_ne_zero ν _ (slab_kernel_pos π hπ β B)
  have tail : ∀ y ∈ Lᗮ, ‖S y‖ ≤ a*m/2 * ‖y‖ :=
    physical_rows_contract ν Γ p _ _ (slab_kernel_pos π hπ β B) (by positivity : 0 ≤ a*m/2)
      (Tilt.relative π hπ β B hβ.le hn) red
  exact ⟨fin, fun h => trial_one S D ω p L hp unit ha hm hs phys ne tail
    (raw_one Γ K red p L hk hu ha hs h)⟩

#print axioms concrete_trial
#print axioms trial_one
#print axioms raw_one
end ProbeBridge

