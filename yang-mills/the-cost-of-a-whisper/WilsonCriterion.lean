import TorusGridTest
import ResidualCriterion
/-!
Combine the torus construction of the release with its ordered moment
quotient. All inputs needed to compare the two are kept explicit.
The spacing of successful cutoffs can depend on the test and tolerance.
-/
open MeasureTheory YM.Wilson YM.Reflection YM.Ordered YM.Mosco YM.TestWords
  YM.PhysicalTime YM.OperatorForm YM.LocalMatching YM.Blocking YM.Transfer
  Set Filter SchwartzMap
open scoped Topology InnerProductSpace
noncomputable section
namespace ResidualSample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
local instance : FiniteDimensional ℝ E := Module.Finite.trans ℂ E (R := ℝ)
variable (j : E ≃ₗᵢ⋆[ℂ] E) (S : ComplexForms E)
    (unit : S 0 0 = 1) (rp : PolynomialPositive j S)
    (cov : ∀ n (f : Fin n → 𝓢(R4,E)) (t : ℝ), S n (fun i => timeAct t (f i)) = S n f)
    (cluster : ∀ n m (f : Fin n → 𝓢(R4,E)) (g : Fin m → 𝓢(R4,E)),
      BoundedTuple f → BoundedTuple g →
      Tendsto (fun t : ℝ => S (n+m) (Fin.append f (fun i => timeAct t (g i)))) atTop
        (𝓝 (S n f * S m g)))
variable {G W : Type*} [Group G] [Nontrivial G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (π : G →* (W ≃ₗᵢ[ℂ] W)) (hπ : ∀ x : W, Continuous (fun g => π g x))

set_option maxHeartbeats 5400000 in
theorem step {N : ℕ} [NeZero N] (faithful : Function.Injective π)
    (hN : 2 ≤ N) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (reduced : Bool) :
    letI : CompleteSpace (torusSector μ N) :=
      (fixed_closed (gaugeRep (Prod.fst : TorusEdges N → Torus3 N) (endPoint torusShift) μ)).completeSpace_coe
    ∃ T : torusSector μ N →L[ℂ] torusSector μ N, IsWilsonStep μ π hπ N β reduced T ∧
      ∃ ω : torusSector μ N, ∃ D : torusSector μ N →ₗ.[ℂ] torusSector μ N,
        VacuumHamiltonian T a ω D := by
  let Γ := gaugeRep (Prod.fst : TorusEdges N → Torus3 N) (endPoint torusShift) μ
  let : CompleteSpace (torusSector μ N) := (fixed_closed Γ).completeSpace_coe
  let ν := productHaar (TorusEdges N) μ
  let U := normalizedSlab (kernelOperator ν (slabKernel π hπ β (torusPotential π hπ N β reduced)))
  obtain ⟨Ω,mem,red,H,_,_,_,phys,_⟩ :=
    torus_wilson_finite_test μ π hπ faithful hN hβ ha reduced
  exact ⟨physicalSlab Γ U red,⟨red,rfl⟩,⟨ContinuousMap.toLp 2 ν ℂ Ω,mem⟩,
    partIn (torusSector μ N) H,phys⟩

include cov cluster in
set_option maxHeartbeats 9000000 in
theorem wilson (faithful : Function.Injective π)
    {N : ℕ → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i)
    {β a : ℕ → ℝ} (hβ : ∀ i, 0 < β i) (ha : ∀ i, 0 < a i)
    (az : Tendsto a atTop (𝓝 0)) (reduced : ℕ → Bool) :
    let p := momentQuotient j S unit rp
    let V := fun i => torusSector μ (N i)
    ∃ T : ∀ i, V i →L[ℂ] V i, (∀ i, IsWilsonStep μ π hπ (N i) (β i) (reduced i) (T i)) ∧
      ∃ H : p.Space →ₗ.[ℂ] p.Space, ∃ sa : IsSelfAdjoint H,
      ∃ nn : ∀ u : H.domain, 0 ≤ (inner ℂ u.val (H u)).re,
        HasGenerator (heatFlow H sa nn) H ∧ H.ker = ℂ ∙ p.insert compactOne ∧
        (∀ t, 0 ≤ t → ∀ x, heatFlow H sa nn t (p.insert x) = p.insert (timeSpan t x)) ∧
        ∃ A : Set (testSpan E), A.Countable ∧ p.FormDense A ∧
        ∀ (z y : testSpan E → ∀ i, V i),
          (∀ x ∈ A, Tendsto (fun i => ‖z x i‖^2) atTop
            (𝓝 (p.connectedValue timeSpan compactOne x 0))) →
          (∀ x ∈ A, Tendsto (gridPair T a (z x) 1) atTop
            (𝓝 (p.connectedValue timeSpan compactOne x 1))) →
          (∀ x ∈ A, Tendsto (fun i => ‖T i (z x i - y x i)‖) atTop (𝓝 0)) →
          (∃ x ∈ A, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, δ ≤ ‖z x i‖^2) →
          ∀ m : ℝ, 0 < m →
            (ContinuumSpectralConclusion H sa (heatFlow H sa nn) (p.insert compactOne) m ↔
              Passes T a A z y m) := by
  intro p V
  let : ∀ i, CompleteSpace (V i) := fun i =>
    (fixed_closed (gaugeRep (Prod.fst : TorusEdges (N i) → Torus3 (N i))
      (endPoint torusShift) μ)).completeSpace_coe
  choose T st using fun i => step μ π hπ faithful (hN i) (hβ i) (ha i) (reduced i)
  obtain ⟨A,ct,dense⟩ := p.separableSpace_iff_formDense.mp (momentQuotient_separable j S unit rp)
  obtain ⟨H,sa,nn,gen,ker,act⟩ := momentQuotient_generator j S unit rp cov cluster
  refine ⟨T,fun i => (st i).1,H,sa,nn,gen,ker,act,A,ct,dense,?_⟩
  intro z y
  exact criterion p timeSpan compactOne H sa nn (momentQuotient_unit j S unit rp) ker act T a
    ha az (fun i => (st i).2) A dense z y

theorem failure {X : Type*} {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] (T : ∀ i, V i →L[ℂ] V i) (a : ℕ → ℝ)
    (A : Set X) (z y : X → ∀ i, V i) (m : ℝ) (h : ¬ Passes T a A z y m) :
    ∃ x ∈ A, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop,
      ‖z x i‖^2 * Real.exp (-m) + ε < gridPair T a (y x) 1 i := by
  unfold Passes at h
  push Not at h
  exact h

#print axioms step
#print axioms wilson
#print axioms failure
end ResidualSample

