import TorusClock
import SampledThreshold

/-!
Client of the ordered-moment endpoint of Shabir, Gunara and Faizal.
Compare WilsonOrderedThreshold and SampledThreshold, revision 146.
Keep their continuum framework. Change both the rate test and what is
powered in the moment comparison. All the hypotheses below are explicit.
-/
open MeasureTheory YM.Wilson YM.Reflection YM.Ordered YM.Mosco YM.TestWords
  YM.PhysicalTime YM.OperatorForm YM.LocalMatching Set Filter SchwartzMap
open scoped Topology InnerProductSpace
noncomputable section
namespace ProbeClock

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
set_option maxHeartbeats 8000000 in
theorem finite_matrix_threshold
    (faithful : Function.Injective π)
    {N : ℕ → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i)
    {β a : ℕ → ℝ} (hβ : ∀ i, 0 < β i) (ha : ∀ i, 0 < a i)
    (h0 : Tendsto a atTop (𝓝 0)) (reduced : ℕ → Bool) :
    let p := momentQuotient j S unit rp
    let V := fun i => torusSector μ (N i)
    ∃ (T : ∀ i, V i →L[ℂ] V i) (ω : ∀ i, V i),
      (∀ i, IsWilsonStep μ π hπ (N i) (β i) (reduced i) (T i) ∧
        ‖ω i‖ = 1 ∧ T i (ω i) = ω i) ∧
      ∃ H : p.Space →ₗ.[ℂ] p.Space, ∃ sa : IsSelfAdjoint H,
      ∃ nn : ∀ u : H.domain, 0 ≤ (inner ℂ u.val (H u)).re,
        HasGenerator (heatFlow H sa nn) H ∧ H.ker = ℂ ∙ p.insert compactOne ∧
        (∀ t, 0 ≤ t → ∀ y, heatFlow H sa nn t (p.insert y) = p.insert (timeSpan t y)) ∧
        ∃ A : Set (testSpan E), A.Countable ∧ p.FormDense A ∧
        ∀ m : ℝ, 0 < m →
          (∀ᶠ i in atTop, ∃ n, Tilt.allowed (N i) (β i) (a i) m n ∧
            Valid (T i) (ω i) (torusRows μ π hπ (N i) (β i) (reduced i) (ω i) n) (a i) m) ∧
          ∀ (d : ℕ → ℕ) (P : ∀ i, V i →L[ℂ] V i),
          let L := fun i => torusRows μ π hπ (N i) (β i) (reduced i) (ω i) (d i)
          (∀ᶠ i in atTop, Tilt.allowed (N i) (β i) (a i) m (d i) ∧
            Projects (L i) (P i) ∧ OneRate (T i) (ω i) (L i) (a i) m) →
          ∀ z : testSpan E → ∀ i, V i,
            (∀ x ∈ A, ∀ᶠ i in atTop, inner ℂ (ω i) (z x i) = 0) →
            (∀ x ∈ A, ∀ k : ℕ, Tendsto (reading T P a (z x) k) atTop
              (𝓝 (p.connectedValue timeSpan compactOne x k))) →
            (∃ x ∈ A, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, δ ≤ ‖z x i‖^2) →
            ContinuumSpectralConclusion H sa (heatFlow H sa nn) (p.insert compactOne) m := by
  intro p V
  choose T ω step using fun i => torus_clock μ π hπ faithful (hN i) (hβ i) (ha i) (reduced i)
  obtain ⟨H,sa,nn,gen,ker,act,A,ct,dense,edge⟩ :=
    sampled_transfer_threshold j S unit rp cov cluster
  refine ⟨T,ω,fun i => ⟨(step i).1,(step i).2.1,(step i).2.2.1⟩,H,sa,nn,gen,ker,act,A,ct,dense,?_⟩
  intro m hm
  have small : ∀ᶠ i in atTop, a i * m ≤ 1/2 := by
    have lim : Tendsto (fun i => a i * m) atTop (𝓝 0) := by simpa using h0.mul_const m
    exact lim.eventually (ge_mem_nhds (by norm_num))
  constructor
  · filter_upwards [small] with i h
    obtain ⟨⟨n,deg⟩,cert⟩ := (step i).2.2.2 m hm h
    exact ⟨n,deg,cert n deg⟩
  intro d P L test z centered observed nonzero
  have rows : ∀ᶠ i in atTop, Valid (T i) (ω i) (L i) (a i) m := by
    filter_upwards [small,test] with i h b
    exact ((step i).2.2.2 m hm h).2 _ b.1
  have decay : ∀ᶠ i in atTop, ∀ v : V i, inner ℂ (ω i) v = 0 → ∀ n : ℕ,
      (inner ℂ v ((T i ^ n) v)).re ≤ ‖v‖^2 * Real.exp (-m * (n * a i)) := by
    filter_upwards [rows,test] with i r b
    exact r.2.2.2 b.2.2
  apply edge T ω a ha h0 m hm decay z centered _ nonzero
  have agree : ∀ᶠ i in atTop, Agreement (T i) (P i) (a i) m := by
    filter_upwards [rows,test] with i r b
    exact r.2.2.1 _ b.2.1
  intro x hx k
  exact (comparison T P a (z x) h0 m agree
    (fun j : ℕ => p.connectedValue timeSpan compactOne x j)).mp (observed x hx) k

#print axioms finite_matrix_threshold
end ProbeClock
