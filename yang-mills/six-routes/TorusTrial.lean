import Travel

/-!
Stationary Hilbert-space calculation on the released Wilson torus.
Centering follows the seam argument in Shabir, Gunara and Faizal,
Winding146.centered. The frame test replaces the three-word flatness premise.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Module Filter YM.Blocking YM.Wilson YM.Wilson.TorusProbe
  YM.Wilson.CenterSeam YM.Flux YM.Spin130 YM.OperatorForm YM.PhysicalTime YM.Wind146
open scoped InnerProductSpace ComplexOrder Classical ProbabilityTheory
namespace SixRoutes
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
local notation "G" => SU 2
local notation "V" => EuclideanSpace ℂ (Fin 2)
local notation "v₀" => EuclideanSpace.basisFun (Fin 2) ℂ (0 : Fin 2)
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)
local notation "W" => wilsonTerm π₂
variable {N : ℕ}
local notation "X" => TorusEdges N → G
local notation "Z" => z 1 ^ 1
local notation "gAct" => gaugeAction (Prod.fst : TorusEdges N → Torus3 N) (endPoint torusShift)

open YM.Transfer
variable [NeZero N]
variable {β : ℝ} {r : Bool}
local notation "μ₂" => suHaar 2
local notation "ν" => productHaar (TorusEdges N) μ₂
local notation "K" => slabKernel π₂ hπ₂ β (torusPotential π₂ hπ₂ N β r)
local notation "A" => kernelOperator ν K
local notation "Γ" => gaugeRep (Prod.fst : TorusEdges N → Torus3 N) (endPoint torusShift) μ₂


def budget (n : ℕ) := 480 * (n:ℝ)^2 * shellConstant 8

theorem centeredSignal (d : Slice μ₂ π₂ hπ₂ β r N) (hb : 0 < β)
    {i j : Fin 6} (ne : i ≠ j) :
    ∃ e : d.Center, ⇑e.val =ᵐ[groundLaw ν d.Ω] ⇑(signal i j) := by
  let : Nontrivial G := su_two_nontrivial
  obtain ⟨ht,_,_,_,_,_,_,unique,inv,_⟩ :=
    wilson_vacuum Prod.fst (endPoint torusShift) μ₂ π₂ hπ₂ (@torusBase N)
      torusLoop torusRev (torusOffset N β r) su_two_faithful hb
  have gi (g x) : d.Ω (gAct g x) = d.Ω x := by
    rw [unique d.Ω d.unit ((normalized_fixed_iff A ht _).mp d.vac) d.pos]
    exact inv _ _
  let ρ := groundLaw ν d.Ω
  let : IsProbabilityMeasure ρ := groundLaw_probability ν d.Ω d.unit
  let u := ContinuousMap.toLp 2 ρ ℂ (signal i j)
  have ae : ⇑u =ᵐ[ρ] ⇑(signal i j) := ContinuousMap.coeFn_toLp ρ _
  suffices h : u ∈ d.Center from ⟨⟨u,h⟩,ae⟩
  rw [show u ∈ d.Center ↔ _ from
    weighted_centered_iff Prod.fst (endPoint torusShift) μ₂ d.Ω d.pos gi u]
  constructor
  · intro g
    exact ((groundLaw_preserving ν d.Ω _ (gauge_haar Prod.fst (endPoint torusShift) μ₂ g)
      (gi g)).quasiMeasurePreserving.ae_eq_comp ae).trans
        (EventuallyEq.trans (Eventually.of_forall (invariant i j g)) ae.symm)
  · rw [integral_congr_ae ae]
    obtain ⟨k,hk⟩ := odd (N:=N) i j ne
    have hz (g : G) : Z * g = g * Z :=
      (Subgroup.mem_center_iff.mp (z_central (by decide : 0 < 1)) g).symm
    have mp := (vacuum k 0 Z π₂ hπ₂ β r μ₂ hz su_two_faithful hb d).2.2
    have b := integral_map mp.measurable.aemeasurable
      ((signal i j).continuous.aestronglyMeasurable (μ:=Measure.map _ ρ))
    rw [mp.map_eq] at b
    simp only [hk,integral_neg] at b
    exact neg_eq_self.mp b.symm

theorem action (d : Slice μ₂ π₂ hπ₂ β r N) (hb : 0 < β) (hN : 2 ≤ N)
    (i j : Fin 6) :
    let Q := groundLaw ν d.Ω ⊗ₘ groundTransition ν K d.Ω ‖A‖
    (∫ v, ‖signal i j v.1 - signal i j v.2‖^2 ∂Q) ≤
      96*(N:ℝ)^2*(shellConstant 8/β) := by
  let : Nontrivial G := su_two_nontrivial
  let : IsProbabilityMeasure (groundLaw ν d.Ω) := groundLaw_probability ν d.Ω d.unit
  obtain ⟨_,mk,_⟩ := row_facts μ₂ π₂ hπ₂ β r N d
  let : IsMarkovKernel (groundTransition ν K d.Ω ‖A‖) := mk
  have mean := mean_action_uniform_upper μ₂ π₂ hπ₂ β r N su_two_faithful hN hb d
  rw [finrank_euclideanSpace,Fintype.card_fin] at mean
  exact energy _ (div_nonneg (shellConstant_pos 8).le hb.le)
    (fun e => (single_jump d hb e).trans (mul_le_mul_of_nonneg_left mean (by norm_num))) i j

theorem trial (d : Slice μ₂ π₂ hπ₂ β r N) (hb : 0 < β) (hN : 2 ≤ N) :
    ∃ (i j : Fin 6) (e : d.Center), i ≠ j ∧
      (⇑e.val =ᵐ[groundLaw ν d.Ω] ⇑(signal i j)) ∧ 1/10 ≤ ‖e‖^2 ∧
      β*(‖e‖^2 - (inner ℂ e (d.R e)).re) ≤ budget N * ‖e‖^2 := by
  let ρ := groundLaw ν d.Ω
  let : IsProbabilityMeasure ρ := groundLaw_probability ν d.Ω d.unit
  obtain ⟨i,j,ne,t⟩ := SixRoutes.pick ρ
  obtain ⟨e,he⟩ := centeredSignal d hb ne
  have mass : 1/10 ≤ ‖e‖^2 := by
    have eq : e.val = ContinuousMap.toLp 2 ρ ℂ (signal i j) :=
      Lp.ext (he.trans (ContinuousMap.coeFn_toLp ρ (p:=2) (𝕜:=ℂ) (signal i j)).symm)
    change 1/10 ≤ ‖e.val‖^2
    rw [eq,continuous_L2_norm_sq]
    exact t
  have q := action d hb hN i j
  dsimp only at q
  rw [slice_test_pair_energy μ₂ π₂ hπ₂ β r N d e _ he,← mul_div_assoc,
      le_div_iff₀ hb] at q
  refine ⟨i,j,e,ne,he,mass,?_⟩
  have v := mul_le_mul_of_nonneg_left mass (show 0 ≤ (N:ℝ)^2*shellConstant 8 from
    mul_nonneg (sq_nonneg _) (shellConstant_pos _).le)
  unfold budget
  linarith only [v,q]

#print axioms centeredSignal
#print axioms action
#print axioms trial
end SixRoutes

