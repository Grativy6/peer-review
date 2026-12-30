import Single
/-! A largest allowed single-link change exists. -/
open MeasureTheory Filter YM.Wilson BothTurns AllAtOnce
open scoped Topology
noncomputable section
namespace SiteFloor
set_option maxHeartbeats 1500000
variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) (hπ : ∀ v, Continuous (fun g => π g v))

omit [IsTopologicalGroup G] [FiniteDimensional ℂ V] in
include hπ in
theorem closed_size (b : ℝ) : IsClosed {g : G | Size π g b} := by
  change IsClosed {g : G | ∀ z, ‖π g z - z‖ ≤ b * ‖z‖}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun z =>
    isClosed_le ((hπ z).sub continuous_const).norm continuous_const

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {N : ℕ} [NeZero N] (ν : Measure (TorusEdges N → G)) [ν.IsHaarMeasure]
  [IsProbabilityMeasure ν] (F : C(TorusEdges N → G,ℂ))

omit [FiniteDimensional ℂ V] [IsProbabilityMeasure ν] in
include hπ in
theorem peaks {b : ℝ} (hb : 0 ≤ b) (j : TorusEdges N) :
    ∃ g : G, Size π g b ∧ ∀ t : G, Size π t b →
      distMove ν F (turn j t)^2 ≤ distMove ν F (turn j g)^2 := by
  let S := {g : G | Size π g b}
  have one : (1 : G) ∈ S := by
    intro z
    rw [map_one]
    change ‖z-z‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg hb (norm_nonneg _)
  have per (j : TorusEdges N) :
      ∃ g : G, g ∈ S ∧ ∀ t ∈ S, distMove ν F (turn j t)^2 ≤ distMove ν F (turn j g)^2 := by
    have ct : Continuous (turn j : G → TorusEdges N → G) := by
      apply continuous_pi
      intro k
      by_cases e : k=j <;> simp [AllAtOnce.turn,e,continuous_const,continuous_id']
    obtain ⟨g,gs,hi⟩ := (closed_size π hπ b).isCompact.exists_isMaxOn ⟨1,one⟩
      ((cost_continuous ν F).comp ct).continuousOn
    exact ⟨g,gs,fun _ hx => hi hx⟩
  exact per j

#print axioms peaks
omit [FiniteDimensional ℂ V] [IsProbabilityMeasure ν] in
include hπ in
theorem largest {b : ℝ} (hb : 0 ≤ b) :
    ∃ j : TorusEdges N, ∃ g : G, Size π g b ∧ ∀ k : TorusEdges N, ∀ t : G, Size π t b →
      distMove ν F (turn k t)^2 ≤ distMove ν F (turn j g)^2 := by
  have per := peaks π hπ ν F hb
  choose g ok peak using per
  obtain ⟨j,_,big⟩ := Finset.univ.exists_max_image
    (fun l => distMove ν F (turn l (g l))^2) Finset.univ_nonempty
  exact ⟨j,g j,ok j,fun k t h => (peak k t h).trans (big k (Finset.mem_univ k))⟩

#print axioms closed_size
#print axioms largest
end SiteFloor
