import Center
/-! Adapt the sparse-to-grid transfer in Room B's OneDirection to the variational statistic. -/
open MeasureTheory AllAtOnce BothTurns OrchardDirection YM.Wilson YM.Wilson.TorusProbe YM.Blocking
open scoped Topology ComplexOrder InnerProductSpace Classical
noncomputable section
namespace RareResponse
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 490000
section Physical
variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (π : G →* (W ≃ₗᵢ[ℂ] W)) (hπ : ∀ v, Continuous (fun g => π g v))
    {N : ℕ} [NeZero N] {β : ℝ} (hb : 0 < β)
local notation "E" => TorusEdges N
local notation "ν" => productHaar E μ
local notation "J" => ContinuousMap.toLp 2 ν ℂ
local notation "H" => torusSector μ N
local notation "K" => slabKernel π hπ β (torusPotential π hπ N β false)
local notation "R" => kernelOperator ν K
variable (d : Slice μ π hπ β false N) (T : torusSector μ N →L[ℂ] torusSector μ N)
    (step : IsWilsonStep μ π hπ N β false T)

include hb step in
theorem sparse_value (hN : 2 ≤ N)
    {D : Set E} (sp : SparseColumns D) (g : D → G) (sets : D → Set (E → G))
    (arrow : ∀ i j : D, i ≠ j → turn i.val (g i) ∈ sets j ∨ turn j.val (g j) ∈ sets i)
    (small : ∀ j, Size π (g j) (radius β))
    (v : H) (F : C(E → G,ℂ)) (id : v.val = J (d.Ω*F)) :
    (∑ j : D, value ν d.Ω (Real.exp 1) (turn j.val (g j)) (sets j) F) ≤
      (‖v‖^2 - ‖T v‖^2) := by
  have kp : ∀ x y, 0 < K x y := slab_kernel_pos _ _ _ _
  have rp : 0 < ‖R‖ := norm_pos_iff.mpr (kernel_operator_ne_zero ν K kp)
  have heig : R (J d.Ω) = (‖R‖:ℂ) • J d.Ω := (normalized_fixed_iff _ rp _).mp d.vac
  have eq := ground_row ν K d.Ω ‖R‖ kp heig
  obtain ⟨G₀,next⟩ := BothTurns.realize μ π hπ d T step v
  rw [← step_prediction μ π hπ d T step v F G₀ id next]
  have geometry := separate π hπ β d.Ω ‖R‖ sp g (fun _ _ => 0)
    ⟨fun _ => continuous_const,fun _ _ => by norm_num,fun _ _ _ _ => rfl⟩
  exact center_pair ν K d.Ω kp d.pos rp eq (fun j : D => turn j.val (g j)) sets
    arrow geometry (Real.exp_pos 1)
    (fun j => two_wings π hπ β d.Ω ‖R‖ hb hN j.val (small j)) F G₀

include hb step in
theorem four_value (hN : 2 ≤ N) (even : 2 ∣ N) (g : E → G) (sets : E → Set (E → G))
    (arrow : ∀ i j,i≠j → color even i=color even j →
      turn i (g i) ∈ sets j ∨ turn j (g j) ∈ sets i)
    (small : ∀ j, Size π (g j) (radius β))
    (v : H) (F : C(E → G,ℂ)) (id : v.val = J (d.Ω*F)) :
    (∑ j, value ν d.Ω (Real.exp 1) (turn j (g j)) (sets j) F) ≤
      4 * (‖v‖^2 - ‖T v‖^2) := by
  let f := fun j => value ν d.Ω (Real.exp 1) (turn j (g j)) (sets j) F
  let bound := (‖v‖^2 - ‖T v‖^2)
  have part (c : Color) :
      (∑ j : {i // color even i=c}, f j.val) ≤ bound := by
    apply le_trans _ (sparse_value μ π hπ hb d T step hN (four even c) (fun i => g i.val) (fun i => sets i.val)
      (fun i j ne => arrow _ _ (fun eq => ne (Subtype.ext eq)) (i.property.trans j.property.symm))
      (fun i => small i.val) v F id)
    apply le_of_eq
    exact same_total _ _ (fun j : {i // color even i=c} => f j.val)
  change (∑ i,f i) ≤ _
  rw [← Fintype.sum_fiberwise (color even) f]
  apply le_trans (Finset.sum_le_sum (fun c _ => part c))
  rw [Finset.sum_const,Finset.card_univ,AllAtOnce.count,nsmul_eq_mul,Nat.cast_ofNat]
#print axioms sparse_value
#print axioms four_value
end Physical


end RareResponse
