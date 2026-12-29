import Obstruction
/-!
Physical energy consequence, independent of the static comparison.
The factor N^4 from a sweep across a whole face of the torus is absent.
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

variable [NeZero N]
variable {β : ℝ} {r : Bool}
local notation "μ₂" => suHaar 2
local notation "ν" => productHaar (TorusEdges N) μ₂
local notation "K" => slabKernel π₂ hπ₂ β (torusPotential π₂ hπ₂ N β r)
local notation "A" => kernelOperator ν K
local notation "Γ" => gaugeRep (Prod.fst : TorusEdges N → Torus3 N) (endPoint torusShift) μ₂

local notation "S" => torusSector μ₂ N
local notation "J" => ContinuousMap.toLp 2 ν ℂ

theorem centered_norm (d : Slice μ₂ π₂ hπ₂ β r N) (hb : 0 < β) (hN : 2 ≤ N) :
    1 - ‖d.R‖ ≤ budget N / β := by
  obtain ⟨i,j,e,_,_,mass,loss⟩ := trial d hb hN
  have pos := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10) mass
  have a : (inner ℂ e (d.R e)).re ≤ ‖d.R‖ * ‖e‖^2 :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (d.R.le_opNorm e) (norm_nonneg e)).trans_eq (by ring)))
  rw [le_div_iff₀ hb]
  apply le_of_mul_le_mul_right _ pos
  linarith only [loss,mul_le_mul_of_nonneg_left a hb.le]

omit [NeZero N] in
theorem convert_bound {m a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (small : p ≤ 1/2)
    (low : 1 - Real.exp (-(a*m)) ≤ p) :
    m ≤ 2*p/a := by
  let t := Real.exp (-(a*m))
  have e : 1-t ≤ p := low
  have k : 1/2 ≤ t := by linarith only [small,e]
  have u : (a*m+1)*t ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (le_trans (by norm_num) k)).trans
    unfold t
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [le_div_iff₀ ha]
  by_cases h : 0 ≤ a*m
  · linarith only [mul_le_mul_of_nonneg_left k h,u,e]
  · linarith only [hp,h]

theorem edge (d : Slice μ₂ π₂ hπ₂ β r N) (hb : 0 < β) (hN : 2 ≤ N)
    {a : ℝ} (ha : 0 < a) [CompleteSpace S]
    {T : S →L[ℂ] S} {ω : S} {D : S →ₗ.[ℂ] S}
    (step : IsWilsonStep μ₂ π₂ hπ₂ N β r T) (matchVac : ω.val = J d.Ω)
    (phys : VacuumHamiltonian T a ω D) (small : budget N/β ≤ 1/2) :
    sInf (positiveEnergies D) ≤ 2*(budget N/β)/a := by
  let : Nontrivial G := su_two_nontrivial
  have b := centered_norm d hb hN
  rw [slice_exponent μ₂ π₂ hπ₂ β r N su_two_faithful hN hb ha d step matchVac phys] at b
  exact convert_bound ha (div_nonneg (budget_pos (by omega : 0 < N)).le hb.le) small b

theorem rate (r : Bool) (hN : 2 ≤ N) (hb : 0 < β)
    {a : ℝ} (ha : 0 < a) (small : budget N / β ≤ 1/2) :
    letI : CompleteSpace S := (fixed_closed Γ).completeSpace_coe
    ∃ (T : S →L[ℂ] S) (ω : S) (D : S →ₗ.[ℂ] S),
      IsWilsonStep μ₂ π₂ hπ₂ N β r T ∧ VacuumHamiltonian T a ω D ∧
      (positiveEnergies D).Nonempty ∧ 0 ≤ sInf (positiveEnergies D) ∧
      sInf (positiveEnergies D) ≤ 2*(budget N/β)/a := by
  let : Nontrivial G := su_two_nontrivial
  let : CompleteSpace S := (fixed_closed Γ).completeSpace_coe
  obtain ⟨d,_⟩ := select_mode μ₂ π₂ hπ₂ r su_two_faithful hN hb ha
  obtain ⟨T,ω,D,step,_,vac,phys,ne,_⟩ :=
    column_rows μ₂ π₂ hπ₂ _ r N su_two_faithful hN hb ha d
  exact ⟨T,ω,D,step,phys,ne,Real.sInf_nonneg (fun _ h => h.1.le),
    edge d hb hN ha step vac phys small⟩

#print axioms centered_norm
#print axioms convert_bound
#print axioms edge
#print axioms rate
end SixRoutes

