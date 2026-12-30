import ColumnTurn
/-! Spatial differences evaluated under the one-slice vacuum
probability control the actual squared norm lost by the Wilson step. -/
open MeasureTheory YM.Wilson YM.Wilson.TorusProbe YM.Blocking BothTurns
open scoped InnerProductSpace ComplexOrder Classical
noncomputable section
namespace AllAtOnce
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 460000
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

def price := (1+Real.exp 1)^2
theorem price_pos : 0 < price := by unfold price;positivity

include step in
theorem step_prediction (v : H) (F G₀ : C(E → G,ℂ)) (id : v.val = J (d.Ω*F))
    (next : (T v).val = J (d.Ω*G₀)) :
    (∫ w : trip (E → G), density K d.Ω ‖R‖ w * ‖F w.1-G₀ w.2.1‖^2 ∂triple ν)
    = ‖v‖^2 - ‖T v‖^2 := by
  have kp : ∀ x y, 0 < K x y := slab_kernel_pos _ _ _ _
  have rp : 0 < ‖R‖ := norm_pos_iff.mpr (kernel_operator_ne_zero ν K kp)
  have heig : R (J d.Ω) = (‖R‖:ℂ) • J d.Ω := (normalized_fixed_iff _ rp _).mp d.vac
  have eq := ground_row ν K d.Ω ‖R‖ kp heig
  rw [prediction ν K d.Ω kp d.pos rp eq (slab_kernel_hermitian _ _ _ _),
    ← id,← next]
  have move : (normalizedSlab R) v.val = (T v).val := by obtain ⟨red,rfl⟩ := step; rfl
  have sym : IsSelfAdjoint (normalizedSlab R) := d.hp.isSelfAdjoint
  have e : (inner ℂ v.val ((‖R‖:ℂ)⁻¹ • R (T v).val)).re = ‖(T v).val‖^2 := by
    change (inner ℂ v.val (normalizedSlab R (T v).val)).re = _
    have h : inner ℂ (normalizedSlab R v.val) (T v).val =
        inner ℂ v.val (normalizedSlab R (T v).val) := sym.isSymmetric _ _
    rw [← h,move,norm_sq_eq_re_inner (𝕜:=ℂ)]
    rfl
  rw [e]
  change ‖v‖^2 + ‖T v‖^2 - 2*‖T v‖^2 = _
  ring

include hb step in
theorem spatial_sum (hN : 2 ≤ N)
    {D : Set E} (sp : SparseColumns D) (g : D → G) (φ : D → (E → G) → ℝ)
    (ok : Mask g φ) (small : ∀ j, Size π (g j) (radius β))
    (v : H) (F : C(E → G,ℂ)) (id : v.val = J (d.Ω*F)) :
    (∑ j : D, signal ν d.Ω (φ j) (turn j.val (g j)) F) ≤
      price * (‖v‖^2 - ‖T v‖^2) := by
  have kp : ∀ x y, 0 < K x y := slab_kernel_pos _ _ _ _
  have rp : 0 < ‖R‖ := norm_pos_iff.mpr (kernel_operator_ne_zero ν K kp)
  have heig : R (J d.Ω) = (‖R‖:ℂ) • J d.Ω := (normalized_fixed_iff _ rp _).mp d.vac
  have eq := ground_row ν K d.Ω ‖R‖ kp heig
  obtain ⟨G₀,next⟩ := BothTurns.realize μ π hπ d T step v
  rw [← step_prediction μ π hπ d T step v F G₀ id next]
  exact bank ν K d.Ω kp d.pos rp eq
    (fun j : D => turn j.val (g j)) φ (separate π hπ β d.Ω ‖R‖ sp g φ ok)
    ok.1 ok.2.1 d.unit (Real.exp_pos 1)
    (fun j => two_wings π hπ β d.Ω ‖R‖ hb hN j.val (small j)) F G₀

#print axioms price_pos
#print axioms step_prediction
#print axioms spatial_sum
end AllAtOnce
