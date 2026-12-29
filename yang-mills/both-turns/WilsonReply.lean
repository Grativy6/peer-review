import JointMotion
import WilsonRun
open Module MeasureTheory YM.Wilson YM.Wilson.TorusProbe YM.Blocking
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace BothTurns
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 420000
variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) (hπ : ∀ v, Continuous (fun g => π g v))
    {N : ℕ} [NeZero N] {β : ℝ} (hb : 0 < β)
local notation "E" => TorusEdges N
local notation "ν" => productHaar E μ
local notation "J" => ContinuousMap.toLp 2 ν ℂ
local notation "H" => torusSector μ N
local notation "K" => slabKernel π hπ β (torusPotential π hπ N β false)
local notation "R" => kernelOperator ν K
variable (d : Slice μ π hπ β false N) (T : torusSector μ N →L[ℂ] torusSector μ N)
    (step : IsWilsonStep μ π hπ N β false T)

def price (β : ℝ) (b : TorusEdges N → ℝ) := Real.exp (9*β*energy b)

include hb step in
theorem one_slice_at (v : H) (F : C(E → G,ℂ)) (id : v.val = J (d.Ω * F))
    {b : E → ℝ} {h : E → G} (small : Allows π h b) {c : ℝ}
    (room : β * (energy b + faces b/2) ≤ c) :
    mean ν d.Ω F h ^2 ≤ reply ν d.Ω F h (Real.exp c)*(1+Real.exp c) ∧
    reply ν d.Ω F h (Real.exp c) ≤ (1+Real.exp c) *
      (2*(‖v‖^2-(inner ℂ v (T v)).re)) := by
  have kp : ∀ x y, 0 < K x y := slab_kernel_pos _ _ _ _
  have rp : 0 < ‖R‖ := norm_pos_iff.mpr (kernel_operator_ne_zero ν K kp)
  have heig : R (J d.Ω) = (‖R‖:ℂ) • J d.Ω := (normalized_fixed_iff _ rp _).mp d.vac
  have e := ground_row ν K d.Ω ‖R‖ kp heig
  have p : 0 < Real.exp c := Real.exp_pos _
  refine ⟨response_price ν d.Ω d.pos F p h (unit_weight ν d.Ω d.pos d.unit),?_⟩
  have bd := BothTurns.compare ν K d.Ω kp d.pos rp e F p h
    (curvature π b hπ hb small room)
  rw [motion_eq ν K d.Ω kp d.pos rp e (slab_kernel_hermitian _ _ _ _),← id] at bd
  obtain ⟨red,rfl⟩ := step
  exact bd

include hb step in
theorem one_slice (v : H) (F : C(E → G,ℂ)) (id : v.val = J (d.Ω * F))
    {b : E → ℝ} {h : E → G} (small : Allows π h b) :
    mean ν d.Ω F h ^2 ≤ reply ν d.Ω F h (price β b)*(1+price β b) ∧
    reply ν d.Ω F h (price β b) ≤ (1+price β b) *
      (2*(‖v‖^2-(inner ℂ v (T v)).re)) := by
  apply one_slice_at μ π hπ hb d T step v F id small (c:=9*β*energy b)
  linarith only [mul_le_mul_of_nonneg_left (area b) hb.le]

/- Every output of this Wilson step is the vacuum times a continuous signal. -/
omit [T2Space G] in
include step in
theorem realize (u : H) :
    ∃ F : C(E → G,ℂ), (T u).val = J (d.Ω*F) := by
  let g := (‖R‖:ℂ)⁻¹ • kernelContinuous ν K u.val
  let F : C(E → G,ℂ) :=
    ⟨fun x => g x / d.Ω x,g.continuous.div d.Ω.continuous (fun x => (d.pos x).ne')⟩
  have e : d.Ω*F = g := by
    ext x
    exact mul_div_cancel₀ (g x) (d.pos x).ne'
  refine ⟨F,?_⟩
  rw [e]
  unfold g
  rw [map_smul]
  obtain ⟨red,rfl⟩ := step
  rfl

#print axioms one_slice_at
#print axioms one_slice
#print axioms realize
end BothTurns
