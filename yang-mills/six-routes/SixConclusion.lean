import Blind
import Numbers
/-!
All four properties refer to the same vector on the same Wilson step.
The scale choice is intentionally untuned. The charged vector is not
a substitute for the local tests in a continuum criterion.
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

open YM.Transfer YM.LocalGap YM.Mosco
open scoped NNReal Topology
variable [NeZero N]
variable {β : ℝ} {r : Bool}
local notation "μ₂" => suHaar 2
local notation "ν" => productHaar (TorusEdges N) μ₂
local notation "K" => slabKernel π₂ hπ₂ β (torusPotential π₂ hπ₂ N β r)
local notation "A" => kernelOperator ν K
local notation "Γ" => gaugeRep (Prod.fst : TorusEdges N → Torus3 N) (endPoint torusShift) μ₂

local notation "S" => torusSector μ₂ N

def Result (a β : ℝ) (r : Bool) (i j : Fin 6) (L U : ℝ) : Prop :=
  letI : CompleteSpace S := (fixed_closed Γ).completeSpace_coe
  ∃ (d : Slice μ₂ π₂ hπ₂ β r N) (e : d.Center) (T : S →L[ℂ] S) (ω v : S)
      (D : S →ₗ.[ℂ] S) (sa : IsSelfAdjoint D),
    ∃ nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re,
    IsWilsonStep μ₂ π₂ hπ₂ N β r T ∧ VacuumHamiltonian T a ω D ∧
    i ≠ j ∧ (⇑e.val =ᵐ[groundLaw ν d.Ω] ⇑(signal i j)) ∧
    v = physicalSignal d e ∧ inner ℂ ω v = 0 ∧ 1/10 ≤ ‖v‖^2 ∧
    Prices T v a β L ∧ (positiveEnergies D).Nonempty ∧
    0 ≤ sInf (positiveEnergies D) ∧ sInf (positiveEnergies D) ≤ U ∧
    ∀ (k : ℕ) (b : Fin (k+1) → SliceTest X) (g : ∀ i h x, b i (gAct h x) = b i x),
      (∀ i l x, b i (shift l 0 Z x) = b i x) →
      let u := YM.LocalGap.centered ω (word μ₂ π₂ hπ₂ β r k b g ω)
      (∀ t, 0 ≤ t → inner ℂ u (heatFlow D sa nn t v) = 0) ∧
      (∀ B : Set ℝ≥0, MeasurableSet B → inner ℂ u (energyProjection D sa nn B v) = 0)

theorem assemble {a : ℝ} (hb : 0 < β) (ha : 0 < a)
    (n : ℕ) (hn : N = n^2) (ba : β = (n:ℝ)^6) (aa : a = 1/n) (n2 : 120000 ≤ n)
    {i j : Fin 6} (h : Witness N β a r i j (priceLine n)) :
    Result a β (N:=N) r i j ((n:ℝ)/60000-1/n) (120000/(n:ℝ)) := by
  let : CompleteSpace S := (fixed_closed Γ).completeSpace_coe
  have cl : (120000:ℝ) ≤ n := by exact_mod_cast n2
  have small : edgeLine n ≤ 1 := (clean_edge n).trans
    ((div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by linarith))
  obtain ⟨d,e,T,ω,v,D,step,phys,vac,pos,neq,test,hv,cen,mass,odd,price,lo,up⟩ :=
    compatible hb ha n hn ba aa (by omega) small h
  have pp := phys
  obtain ⟨sa,nn,_⟩ := pp
  refine ⟨d,e,T,ω,v,D,sa,nn,step,phys,neq,test,hv,cen,mass,?_,pos,lo,up.trans (clean_edge n),?_⟩
  · constructor
    · intro k
      obtain ⟨p,b,w⟩ := price.1 k
      exact ⟨p,b,(clean_price n).trans w⟩
    · intro C hc u b
      exact (clean_price n).trans (price.2 C hc b)
  intro k b g neu
  exact invisible d hb ha step vac phys sa nn odd k b g (fun l i => neu i l)

def Run (r : Bool) (n : ℕ) (i j : Fin 6) : Prop :=
  ∃ hn : NeZero (n^2), @Result (n^2) hn (1/n) ((n:ℝ)^6) r i j
    ((n:ℝ)/60000-1/n) (120000/(n:ℝ))

theorem six_routes (r : Bool) (n : ℕ) (hn : 120000 ≤ n) :
    ∃ i j, Run r n i j := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨i,j,nz,w⟩ := untuned r (by omega : 2 ≤ n)
  let : NeZero (n^2) := nz
  exact ⟨i,j,nz,assemble (by positivity) (by positivity) n rfl rfl rfl hn w⟩

theorem same_routes (r : Bool) :
    ∃ i j, ∀ B : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ᶠ n in atTop, Run r n i j ∧ B < (n:ℝ)/60000-1/n ∧ 120000/(n:ℝ) < ε := by
  have h : ∃ᶠ n : ℕ in atTop, ∃ i j, Run r n i j :=
    ((eventually_ge_atTop 120000).mono (fun n hn => six_routes r n hn)).frequently
  obtain ⟨i,hi⟩ := frequently_exists.mp h
  obtain ⟨j,hj⟩ := frequently_exists.mp hi
  refine ⟨i,j,fun B ε hε => hj.and_eventually ?_⟩
  have t : Tendsto (fun n : ℕ => 120000/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (gt_mem_nhds hε),limits_six.1.eventually (gt_mem_nhds zero_lt_one),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (60000*(B+1)))]
    with n a b c
  exact ⟨by linarith only [b,c],a⟩

#print axioms assemble
#print axioms six_routes
#print axioms same_routes
end SixRoutes

