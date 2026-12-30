import Build
/-! A real component with at least half the variance. The vacuum direction
is projected out before selecting the component. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
open SiteFloor
namespace AfterStep
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i


def part (F : C(Config i,ℂ)) (j : Bool) : C(Config i,ℝ) :=
  if j then ⟨fun x => (F x).re,by fun_prop⟩ else ⟨fun x => (F x).im,by fun_prop⟩

theorem centered_spread {v : series i} (ortho : inner ℂ (vac B i) v = 0)
    {F : C(Config i,ℂ)} (id : Represents B i v F) :
    ∃ j, ‖v‖^2 ≤ 2 * spread ν (weight (wave B i)) (part F j) := by
  let w := weight (wave B i)
  let a := ∫ x, w x * (F x).re ∂ν
  let b := ∫ x, w x * (F x).im ∂ν
  let c : ℂ := ⟨a,b⟩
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
  have le : ‖v‖^2 ≤ ‖v - c • vac B i‖^2 := by
    rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,← inner_conj_symm,ortho]
    simp
  have h : ‖v‖^2 ≤ spread ν w (part F true) + spread ν w (part F false) := by
    apply le.trans
    change ‖(v-c • vac B i).val‖^2 ≤ (∫ x, w x*((F x).re-a)^2 ∂ν) +
      (∫ x, w x*((F x).im-b)^2 ∂ν)
    have cw : Continuous w := wc _
    unfold Represents at rep
    rw [rep,weight_norm ν (wave B i) f (B.d (cell i)).pos,← integral_add
      (int ν (by fun_prop)) (int ν (by fun_prop))]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with x
    change w x*‖F x-c‖^2 = _
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    simp only [c]
    ring
  rcases le_total (spread ν w (part F true)) (spread ν w (part F false)) with l|l
  · exact ⟨false, h.trans (by change _ ≤ 2*spread ν w _; linarith)⟩
  exact ⟨true,h.trans (by change _ ≤ 2*spread ν w _; linarith)⟩

theorem vanish {f : C(Config i,ℝ)}
    (q : ∀ j, quiet (fun l : Edge i => (AllAtOnce.turn l : SU 2 → Config i)) j f) :
    spread ν (weight (wave B i)) f = 0 := by
  have same (x y : Config i) : f x = f y := by
    by_contra ne
    obtain ⟨j,z,d⟩ := exists_nonconstant_link_slice f ⟨x,y,ne⟩
    obtain ⟨g,h,m⟩ := d
    have eq : AllAtOnce.turn j (g*h⁻¹) * Function.update z j h = Function.update z j g := by
      funext l
      by_cases hit : l=j <;> simp [AllAtOnce.turn,hit]
    apply m
    rw [← eq]
    exact q j _ _
  have mean : (∫ x, weight (wave B i) x * f x ∂ν) = f 1 := by
    conv_lhs => enter [2,x,2]; rw [same x 1]
    rw [integral_mul_const,unit_weight ν _ (B.d (cell i)).pos (B.d (cell i)).unit,one_mul]
  unfold spread
  rw [mean]
  have zero (x) : f x - f 1 = 0 := sub_eq_zero.mpr (same x 1)
  simp [zero]

#print axioms centered_spread
#print axioms vanish
end AfterStep
