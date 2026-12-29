import WilsonSectorTorus
import BandReader
import WilsonTilt

/-!
This client uses the exact family and quantifier order in
YM.Wilson.torus_wilson_finite_test (Shabir, Gunara and Faizal, rev. 146).
It keeps the same physical space, same truncated kernel and same error
budget. The admissible degrees include all the originals and the sharper tilt.
-/
open MeasureTheory Module YM.Blocking YM.PhysicalTime YM.OperatorForm YM.Transfer Set YM.Wilson
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace ProbeBridge

/-- An interface for a given finite probe space on the physical theory. -/
def ReadsBand {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (S : V →L[ℂ] V) (D : V →ₗ.[ℂ] V) (Ω : V)
    (L : Submodule ℂ V) (a m : ℝ) : Prop :=
  Ω ∈ L ∧ ∃ _ : FiniteDimensional ℂ L,
    (∀ y ∈ Lᗮ, ‖S y‖ ≤ a*m/2 * ‖y‖) ∧
    (∀ v, ‖S v - L.starProjection (S v)‖ ≤ a*m/2 * ‖v‖) ∧
    (∀ (E : ℝ) (v : V), transferForm a S v ≤ E*‖v‖^2 →
        (1-a*E-a*m/2)*‖v‖ ≤ ‖L.starProjection v‖) ∧
    ((∀ x ∈ L, inner ℂ Ω x = 0 → m*‖x‖^2 ≤ transferForm a S x) →
        m ≤ sInf (positiveEnergies D) ∧ finitePhysicalBounds D Ω m) ∧
    (m ≤ sInf (positiveEnergies D) → ∀ x ∈ L, inner ℂ Ω x = 0 →
        normalizedGap a m * ‖x‖^2 ≤ transferForm a S x)

theorem readout {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (S : V →L[ℂ] V) (D : V →ₗ.[ℂ] V) (Ω : V)
    (L : Submodule ℂ V) [FiniteDimensional ℂ L] (hΩ : Ω ∈ L)
    {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (hs : a*m ≤ 1/2)
    (phys : VacuumHamiltonian S a Ω D) (ne : (positiveEnergies D).Nonempty)
    (tail : ∀ y ∈ Lᗮ, ‖S y‖ ≤ a*m/2 * ‖y‖) :
    ReadsBand S D Ω L a m := by
  have he : 0 ≤ a*m/2 := by positivity
  exact ⟨hΩ, inferInstance, tail,
    capture_image S L (symm_norm S D Ω ha phys).1 he tail,
    fun _ => capture_mean S D Ω L ha phys he tail,
    spectral_of_one_rate S D Ω L hΩ ha hm hs phys ne tail,
    necessary_rate S D Ω L ha hm phys⟩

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
/-- The actual gauge-projected torus probe bank, with positive time a.
The vacuum and Hamiltonian are chosen BEFORE m and the cutoff n. -/
theorem torus_probes (faithful : Function.Injective π) (hN : 2 ≤ N)
    {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (reduced : Bool) :
    let B := spatialPotential Prod.fst (endPoint torusShift) π hπ β
      (@torusBase N) torusLoop torusRev (torusOffset N β reduced)
    let T := normalizedSlab (kernelOperator ν (slabKernel π hπ β B))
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
          ReadsBand S D ω (physicalRows ν Γ ω (truncatedSlab π hπ β B n)) a m := by
  intro B T V
  let : CompleteSpace V := (fixed_closed Γ).completeSpace_coe
  obtain ⟨Ω,mem,red,H,unit,positive,whole,phys,ne,all⟩ :=
    torus_wilson_finite_test μ π hπ faithful hN hβ ha reduced
  refine ⟨Ω,mem,red,H,unit,positive,whole,phys,ne,?_⟩
  intro m hm hs
  obtain ⟨⟨first,hfirst⟩,_⟩ := all m hm hs
  refine ⟨⟨first,Tilt.at_two hfirst⟩,?_⟩
  intro n hn
  let ω : V := ⟨J Ω,mem⟩
  let L := physicalRows ν Γ ω (truncatedSlab π hπ β B n)
  have hΩ : ω ∈ L := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have fd : FiniteDimensional ℂ L := physical_rows_finite ν Γ ω _
    (truncated_slab_finite π hπ β B n)
  have tail : ∀ y ∈ Lᗮ, ‖physicalSlab Γ T red y‖ ≤ a*m/2 * ‖y‖ :=
    physical_rows_contract ν Γ ω _ _ (slab_kernel_pos π hπ β B) (by positivity : 0 ≤ a*m/2)
      (Tilt.relative π hπ β B hβ.le hn) red
  exact readout _ _ _ _ hΩ ha hm hs phys ne tail

#print axioms readout
#print axioms torus_probes
end ProbeBridge

