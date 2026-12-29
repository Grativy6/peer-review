import WilsonCriterion
import Scale
/-!
The earlier Wilson step construction and moment generator are reused.
The pair data and comparison with the continuum are hypotheses.
-/
open MeasureTheory YM.Wilson YM.Reflection YM.Ordered YM.Mosco YM.TestWords
  YM.PhysicalTime YM.OperatorForm YM.LocalMatching YM.Blocking YM.Transfer
  Set Filter SchwartzMap
open scoped Topology InnerProductSpace
noncomputable section
namespace PairScale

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

include cov cluster in
set_option maxHeartbeats 9000000 in
theorem torus (faithful : Function.Injective π)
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
        ∀ {J K : ℕ → Type*}
          [∀ i, NormedAddCommGroup (J i)] [∀ i, InnerProductSpace ℝ (J i)] [∀ i, CompleteSpace (J i)]
          [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)] [∀ i, CompleteSpace (K i)]
          (z : testSpan E → ∀ i, V i) (b : testSpan E → ∀ i, Probe (J i) (K i)),
          (∃ x, 0 < p.connectedValue timeSpan compactOne x 1) →
          (∀ x ∈ A, Tendsto (Later.read T a (z x) 1) atTop
            (𝓝 (p.connectedValue timeSpan compactOne x 1))) →
          (∀ x ∈ A, Tendsto (Later.read T a (z x) 2) atTop
            (𝓝 (p.connectedValue timeSpan compactOne x 2))) →
          ∀ m : ℝ, 0 < m →
            ((∀ x ∈ A, 0 < p.connectedValue timeSpan compactOne x 2 →
              ∃ᶠ i in atTop, ∃ C : ℝ, Certified (T i) (a i) (β i) (z x i) (b x i) C ∧
                m*a i*(1+β i*C) ≤ 1) →
              ContinuumSpectralConclusion H sa (heatFlow H sa nn) (p.insert compactOne) m) ∧
            (¬ ContinuumSpectralConclusion H sa (heatFlow H sa nn) (p.insert compactOne) m →
              ∃ x ∈ A, ∀ᶠ i in atTop, ∀ C : ℝ, Certified (T i) (a i) (β i) (z x i) (b x i) C →
                1/m-a i < a i*β i*C) := by
  intro p V
  let : ∀ i, CompleteSpace (V i) := fun i =>
    (fixed_closed (gaugeRep (Prod.fst : TorusEdges (N i) → Torus3 (N i))
      (endPoint torusShift) μ)).completeSpace_coe
  choose T st using fun i => ResidualSample.step μ π hπ faithful (hN i) (hβ i) (ha i) (reduced i)
  obtain ⟨A,ct,dense⟩ := p.separableSpace_iff_formDense.mp (momentQuotient_separable j S unit rp)
  obtain ⟨H,sa,nn,gen,ker,act⟩ := momentQuotient_generator j S unit rp cov cluster
  refine ⟨T,fun i => (st i).1,H,sa,nn,gen,ker,act,A,ct,dense,?_⟩
  intro J K _ _ _ _ _ _ z b live one two m hm
  exact ⟨common T a β ha az (fun i => (st i).2) p timeSpan compactOne H sa nn
    (momentQuotient_unit j S unit rp) ker act A dense live z b one two hm,
    fixed_word T a β ha az (fun i => (st i).2) p timeSpan compactOne H sa nn
    (momentQuotient_unit j S unit rp) ker act A dense live z b one two hm⟩

#print axioms torus
end PairScale
