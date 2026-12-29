import TorusTrial
/-!
Same normalized Wilson operator, Haar representation and vacuum as
in the cost-of-a-pair certificate. No replacement transfer.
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

local notation "S" => torusSector μ₂ N
local notation "J" => ContinuousMap.toLp 2 ν ℂ

theorem central (g : G) : Z * g = g * Z :=
  (Subgroup.mem_center_iff.mp (z_central (by decide : 0 < 1)) g).symm

def physicalSignal (d : Slice μ₂ π₂ hπ₂ β r N) (e : d.Center) : S :=
  ⟨groundUnitary ν d.Ω d.pos e.val,
   ((physicalCentered_iff Γ (groundUnitary ν d.Ω d.pos) (J d.Ω) e.val).mp e.property).1⟩

theorem same_norm (d : Slice μ₂ π₂ hπ₂ β r N) (e : d.Center) :
    ‖physicalSignal d e‖ = ‖e‖ :=
  (groundUnitary ν d.Ω d.pos).norm_map e.val

theorem same_center (d : Slice μ₂ π₂ hπ₂ β r N) (e : d.Center)
    (ω : S) (w : ω.val = J d.Ω) : inner ℂ ω (physicalSignal d e) = 0 := by
  change inner ℂ ω.val (groundUnitary ν d.Ω d.pos e.val) = 0
  rw [w]
  exact ((physicalCentered_iff Γ (groundUnitary ν d.Ω d.pos) (J d.Ω) e.val).mp e.property).2

theorem same_reading (d : Slice μ₂ π₂ hπ₂ β r N) (e : d.Center)
    (T : S →L[ℂ] S) (step : IsWilsonStep μ₂ π₂ hπ₂ N β r T) :
    inner ℂ (physicalSignal d e) (T (physicalSignal d e)) = inner ℂ e (d.R e) := by
  obtain ⟨red,rfl⟩ := step
  let U := groundUnitary ν d.Ω d.pos
  let B := slab μ₂ π₂ hπ₂ β r N
  have h : U (d.R e).val = B (U e.val) :=
    centeredTransfer_apply Γ U (J d.Ω) B d.hp d.red d.vac e
  change inner ℂ (U e.val) (B (U e.val)) = inner ℂ e.val (d.R e).val
  rw [← h,U.inner_map_map]

def mirror (k : Fin 3) : S →ₗᵢ[ℂ] S := physical k 0 Z central μ₂

theorem sign_flip (d : Slice μ₂ π₂ hπ₂ β r N) (hb : 0 < β)
    (e : d.Center) {i j : Fin 6} (ne : i ≠ j)
    (he : ⇑e.val =ᵐ[groundLaw ν d.Ω] ⇑(signal i j)) :
    ∃ k, mirror k (physicalSignal d e) = -physicalSignal d e := by
  obtain ⟨k,hk⟩ := odd (N:=N) i j ne
  have vac := (vacuum k 0 Z π₂ hπ₂ β r μ₂ central su_two_faithful hb d).2.1
  let p := physicalSignal d e
  have eq : ⇑p.val =ᵐ[ν] fun u => d.Ω u * signal i j u := by
    filter_upwards [groundUnitary_ae ν d.Ω d.pos e.val,
      (groundLaw_reverse_ac ν d.Ω d.pos).ae_le he] with u hu hh
    exact hu.trans (congrArg (fun x => d.Ω u * x) hh)
  refine ⟨k,Subtype.ext ?_⟩
  change pull k (0 : ZMod N) Z μ₂ p.val = -p.val
  apply Lp.ext
  have mp := preserving (N:=N) k 0 Z μ₂
  refine (Lp.coeFn_compMeasurePreserving p.val mp).trans ?_
  filter_upwards [mp.quasiMeasurePreserving.ae_eq_comp eq,eq,Lp.coeFn_neg p.val] with u t m l
  change p.val (shift k 0 Z u) = d.Ω (shift k 0 Z u) * signal i j (shift k 0 Z u) at t
  change (-p.val) u = -p.val u at l
  change p.val (shift k 0 Z u) = (-p.val) u
  rw [t,vac,hk,l,m,mul_neg]

theorem physical_trial (d : Slice μ₂ π₂ hπ₂ β r N) (hb : 0 < β) (hN : 2 ≤ N)
    (T : S →L[ℂ] S) (ω : S) (step : IsWilsonStep μ₂ π₂ hπ₂ N β r T)
    (w : ω.val = J d.Ω) :
    ∃ v : S, inner ℂ ω v = 0 ∧ 1/10 ≤ ‖v‖^2 ∧ (∃ k, mirror k v = -v) ∧
      β*(‖v‖^2 - (inner ℂ v (T v)).re) ≤ budget N*‖v‖^2 := by
  obtain ⟨i,j,e,hij,he,mass,loss⟩ := trial d hb hN
  refine ⟨physicalSignal d e,same_center d e ω w,?_,sign_flip d hb e hij he,?_⟩
  · rwa [same_norm]
  · rwa [same_norm,same_reading d e T step]

#print axioms central
#print axioms same_norm
#print axioms same_center
#print axioms same_reading
#print axioms sign_flip
#print axioms physical_trial
end SixRoutes

