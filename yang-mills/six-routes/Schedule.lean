import Edge
import NoMotion

/-!
A single untuned schedule. The index n is NOT the number of
spatial links per side. The side count is n². Both the necessary
cost and the upper bound on the energy edge use the same transfer.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Module Filter YM.Blocking YM.Wilson YM.Wilson.TorusProbe
  YM.Wilson.CenterSeam YM.Flux YM.Spin130 YM.OperatorForm YM.PhysicalTime YM.Wind146
open scoped Topology InnerProductSpace ComplexOrder Classical ProbabilityTheory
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

variable [NeZero N]
variable {β : ℝ} {r : Bool}
local notation "μ₂" => suHaar 2
local notation "ν" => productHaar (TorusEdges N) μ₂
local notation "K" => slabKernel π₂ hπ₂ β (torusPotential π₂ hπ₂ N β r)
local notation "A" => kernelOperator ν K
local notation "Γ" => gaugeRep (Prod.fst : TorusEdges N → Torus3 N) (endPoint torusShift) μ₂

local notation "S" => torusSector μ₂ N
local notation "J" => ContinuousMap.toLp 2 ν ℂ
def edgeLine (n : ℕ) := (960 * shellConstant 8) / n

theorem limits_six :
    Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((n^2:ℕ):ℝ) * (1/(n:ℝ))) atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ)^6) atTop atTop ∧
    Tendsto edgeLine atTop (𝓝 0) ∧ Tendsto priceLine atTop atTop := by
  refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_,
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_natCast_atTop_atTop,
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,growth⟩
  apply (tendsto_natCast_atTop_atTop (R:=ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  push_cast
  field_simp

theorem compatible (hb : 0 < β) {a : ℝ} (ha : 0 < a) (n : ℕ) (hn : N = n^2)
    (ba : β = (n:ℝ)^6) (aa : a = 1/n) (n2 : 2 ≤ n) (sml : edgeLine n ≤ 1)
    {i j : Fin 6} (w : Witness N β a r i j (priceLine n)) :
    letI : CompleteSpace S := (fixed_closed Γ).completeSpace_coe
    ∃ (d : Slice μ₂ π₂ hπ₂ β r N) (e : d.Center)
      (T : S →L[ℂ] S) (ω v : S) (D : S →ₗ.[ℂ] S),
      IsWilsonStep μ₂ π₂ hπ₂ N β r T ∧ VacuumHamiltonian T a ω D ∧
      ω.val = J d.Ω ∧ (positiveEnergies D).Nonempty ∧
      i ≠ j ∧ (⇑e.val =ᵐ[groundLaw ν d.Ω] ⇑(signal i j)) ∧
      v = physicalSignal d e ∧ inner ℂ ω v = 0 ∧ 1/10 ≤ ‖v‖^2 ∧
      (∃ k : Fin 3, mirror k v = -v) ∧ Prices T v a β (priceLine n) ∧
      0 ≤ sInf (positiveEnergies D) ∧ sInf (positiveEnergies D) ≤ edgeLine n := by
  let : CompleteSpace S := (fixed_closed Γ).completeSpace_coe
  obtain ⟨d,e,T,ω,v,D,step,phys,_,vac,pos,neq,ht,hv,cen,mass,odd,cost⟩ := w
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have on : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have val : 2 * (budget N / β) / a = edgeLine n := by
    unfold budget edgeLine
    rw [hn,ba,aa]
    push_cast
    field_simp
    ring
  have small : budget N / β ≤ 1/2 := by
    have k := (div_le_iff₀ ha).mp (val.le.trans sml)
    rw [aa,one_mul] at k
    linarith only [k,one_div_le_one_div_of_le zero_lt_one on]
  have two : 2 ≤ N := by rw [hn]; nlinarith
  exact ⟨d,e,T,ω,v,D,step,phys,vac,pos,neq,ht,hv,cen,mass,odd,cost,
    Real.sInf_nonneg (fun _ h => h.1.le),(edge d hb two ha step vac phys small).trans_eq val⟩

#print axioms limits_six
#print axioms compatible
end SixRoutes

