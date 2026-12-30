import Isolate
import Displacement
import StrictLoss
/-! A two-dimensional input always supplies a centered direction.
We do not need either selected winner to be centered individually. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
namespace SiteFloor
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i

theorem pick {x y : series i} (pos : 0 < area2 x y) :
    ∃ v ∈ Submodule.span ℂ ({x,y} : Set (series i)), v ≠ 0 ∧ inner ℂ (vac B i) v = 0 := by
  by_cases h : inner ℂ (vac B i) x = 0
  · refine ⟨x,Submodule.subset_span (by simp),?_,h⟩
    intro k
    simp [area2,k] at pos
  let b := inner ℂ (vac B i) x
  let a := -inner ℂ (vac B i) y
  refine ⟨a • x + b • y,Submodule.mem_span_pair.mpr ⟨a,b,rfl⟩,?_,?_⟩
  · intro e
    have k := change_base x y a b
    rw [e] at k
    have hp := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (show b ≠ 0 from h))) pos
    rw [← k] at hp
    simp [area2] at hp
  · rw [inner_add_right,inner_smul_right,inner_smul_right]
    unfold a b
    ring

theorem centered_endpoint {x y : series i} (pos : 0 < area2 x y) :
    ∃ v ∈ Submodule.span ℂ ({wait B i 1 x,wait B i 1 y} : Set (series i)), v ≠ 0 ∧
      inner ℂ (vac B i) v = 0 ∧ ∃ F : C(Config i,ℂ), Represents B i v F := by
  obtain ⟨w,mem,nz,h⟩ := pick B pos
  have off : w ∉ ℂ ∙ vac B i := by
    intro e
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp e
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K,show ‖vac B i‖ = 1 from B.un _] at h
    simp at h
    simp [h] at nz
  obtain ⟨F,id,_⟩ := active B i w off
  refine ⟨wait B i 1 w,?_,?_,?_,F,id⟩
  · obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp mem
    exact Submodule.mem_span_pair.mpr ⟨a,b,by rw [map_add,map_smul,map_smul]⟩
  · intro hv
    apply survives B i w off
    rw [hv]
    exact Submodule.zero_mem _
  · unfold wait
    rwa [persistent]

theorem centered_move {v : series i} (ortho : inner ℂ (vac B i) v = 0)
    {F : C(Config i,ℂ)} (id : Represents B i v F)
    {M : ℝ} (mp : 0 < M) (hi : ∀ x, weight (wave B i) x ≤ M) :
    ∃ h, ‖v‖^2 / M ≤ distMove ν F h ^ 2 := by
  apply dist_lower
  intro c
  let f := F - ContinuousMap.const (Config i) c
  have rep : Represents B i (v - c • vac B i) f := by
    have e : wave B i * f = wave B i * F - c • wave B i := by
      unfold f
      rw [mul_sub]
      congr 1
      ext x
      simp [mul_comm]
    unfold Represents at id ⊢
    rw [e,map_sub,map_smul,← id,Submodule.coe_sub,Submodule.coe_smul_of_tower,vac,B.vac]
  have size : ‖v‖^2 ≤ ‖v - c • vac B i‖^2 := by
    rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,← inner_conj_symm,ortho]
    simp
  apply (div_le_iff₀ mp).mpr
  apply size.trans
  change ‖(v - c • vac B i).val‖^2 ≤ _
  unfold Represents at rep
  rw [rep,weight_norm ν (wave B i) f (B.d (cell i)).pos,← integral_mul_const]
  have cw := wc (wave B i)
  apply integral_mono (int ν (by fun_prop)) (int ν (by fun_prop))
  intro x
  exact (mul_le_mul_of_nonneg_right (hi x) (sq_nonneg ‖f x‖)).trans_eq (mul_comm _ _)

#print axioms pick
#print axioms centered_endpoint
#print axioms centered_move
end SiteFloor
