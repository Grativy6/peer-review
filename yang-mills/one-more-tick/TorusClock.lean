import MatrixSamples

/-! Wilson lattice instance of the finite clock. The proof uses
the release's IsWilsonStep, torusRows and heat semigroup.
Compare the grid theorem of Shabir, Gunara and Faizal. -/
open MeasureTheory Module YM.Blocking YM.Wilson YM.PhysicalTime YM.OperatorForm
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace ProbeClock
variable {N : ℕ} [NeZero N] {G W : Type*} [Group G] [Nontrivial G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (π : G →* (W ≃ₗᵢ[ℂ] W)) (hπ : ∀ x : W, Continuous (fun g => π g x))
local notation "E" => TorusEdges N
local notation "ν" => productHaar E μ
local notation "Γ" => gaugeRep (Prod.fst : E → Torus3 N) (endPoint torusShift) μ

set_option maxHeartbeats 5400000 in
theorem torus_clock (faithful : Function.Injective π) (hN : 2 ≤ N)
    {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (reduced : Bool) :
    ∃ (T : torusSector μ N →L[ℂ] torusSector μ N) (ω : torusSector μ N),
      IsWilsonStep μ π hπ N β reduced T ∧ ‖ω‖ = 1 ∧ T ω = ω ∧
      ∀ m : ℝ, 0 < m → a*m ≤ 1/2 →
        (∃ n, Tilt.allowed N β a m n) ∧
        ∀ n, Tilt.allowed N β a m n →
          Valid T ω (torusRows μ π hπ N β reduced ω n) a m := by
  let V := fixedSubspace Γ
  let : CompleteSpace V := (fixed_closed Γ).completeSpace_coe
  let B := torusPotential π hπ N β reduced
  let U := normalizedSlab (kernelOperator ν (slabKernel π hπ β B))
  obtain ⟨Ω,mem,red,H,unit,_,_,phys,_,test⟩ :=
    ProbeBridge.torus_probes μ π hπ faithful hN hβ ha reduced
  let ω : V := ⟨ContinuousMap.toLp 2 ν ℂ Ω,mem⟩
  let T := physicalSlab Γ U red
  let D := partIn V H
  refine ⟨T,ω,⟨red,rfl⟩,unit,?_,?_⟩
  · obtain ⟨sa,nn,_,_,eq,ker,_⟩ := phys
    obtain ⟨law,gen⟩ := heat_laws D sa nn
    exact (congrArg (fun A => A ω) eq.symm).trans
      (fixed_of_mem_kernel law D gen
        (show ω ∈ D.ker by rw [ker]; exact Submodule.mem_span_singleton_self _) a ha.le)
  · intro m hm sm
    obtain ⟨ex,h⟩ := test m hm sm
    exact ⟨ex,fun n hn => valid T ω _ D ha hm phys (h n hn)⟩

#print axioms torus_clock
end ProbeClock

