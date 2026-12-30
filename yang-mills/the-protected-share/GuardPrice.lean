import Best
import Ratios
/-! Compare the exact row with the entire chosen plan at the shifted cost.
The rotation and the response must be on the same row. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
open SiteFloor
open AfterStep Separate
open Listening
namespace Guard
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i

theorem toll_upper (p : Plan i (beta u i)) (r : Rows i) (j : Edge i) :
    toll B p r j ≤ contrast u i * rowMass B r j := by
  let h := AllAtOnce.turn j (p.rot j)
  have invh : h⁻¹ = AllAtOnce.turn j ((p.rot j)⁻¹) := by
    funext l
    by_cases e : l=j <;> simp [h,AllAtOnce.turn,e]
  let w := weight (wave B i)
  have cw := wc (wave B i)
  have upper (x) : w (h⁻¹*x) ≤ contrast u i * w x := by
    rw [invh]; exact one_link B _ _ _
  unfold Listening.toll rowMass readingSize
  rw [div_le_iff₀ price_pos,← integral_const_mul,← integral_mul_const]
  apply integral_mono (int ν (by unfold costWeight; fun_prop)) (int ν (by fun_prop))
  intro x
  change costWeight w h (Real.exp 1) x * (r j x)^2 ≤
    contrast u i * (w x * (r j x)^2) * AllAtOnce.price
  have b := shift_price (Real.exp_pos 1).le (ratio_one B i)
    (show 0 ≤ w x from (wpos _ _ ((B.d (cell i)).pos x)).le) (upper x)
  unfold costWeight AllAtOnce.price
  linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ (1+Real.exp 1)*(r j x)^2 by positivity)]

theorem totals (p : Plan i (beta u i)) (r : Rows i) :
    size B r ≤ (1+Real.exp 1) * fullCost B p r ∧ fullCost B p r ≤ contrast u i * size B r := by
  refine ⟨cost_size B p r,?_⟩
  unfold fullCost size
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => toll_upper B p r k

theorem paid {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)}
    {r : Rows i} {j : Edge i} (hit : Champion B F b p r j) :
    rowMass B r j / contrast u i ≤ RareResponse.reading B i p F := by
  have t := local_payment B F b p r hit.1 j
  have l := Separate.row_square (show 0 < contrast u i from Real.exp_pos _) hit.2.1.le t
  rw [hit.2.2.1] at l
  rw [div_le_iff₀ (show 0 < contrast u i from Real.exp_pos _)]
  have one : rowMass B r j ≤ raw B F p j * contrast u i := by
    apply le_of_mul_le_mul_right _ hit.2.1
    linarith only [l]
  have nn (k : Edge i) : 0 ≤ raw B F p k := by
    simpa using local_payment B F b p r hit.1 k 0
  have big : raw B F p j ≤ RareResponse.reading B i p F := by
    unfold RareResponse.reading
    rw [Finset.mul_sum]
    exact Finset.single_le_sum (f:=raw B F p) (fun k _ => nn k) (Finset.mem_univ j)
  exact one.trans (mul_le_mul_of_nonneg_right big (Real.exp_pos _).le)

theorem survives_cut {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)}
    {r : Rows i} {j : Edge i} (hit : Champion B F b p r j) :
    toll B p r j ≤ retainedCost B F b p r (1 / contrast u i) := by
  have h : 1 / contrast u i * toll B p r j ≤ |signed B F b p r j| := by
    rw [hit.2.2.1,abs_of_pos hit.2.1,div_mul_eq_mul_div,one_mul,
      div_le_iff₀ (show 0 < contrast u i from Real.exp_pos _),mul_comm]
    exact toll_upper B p r j
  unfold retainedCost
  apply le_trans _ (Finset.single_le_sum (f:=fun k => Separate.retained (1/contrast u i)
    (toll B p r k) (signed B F b p r k)) (fun l _ => ?_) (Finset.mem_univ j))
  · exact le_of_eq (ite_eq_left h).symm
  · unfold Separate.retained
    split
    · exact toll_nonneg B p r _
    · exact le_rfl

#print axioms toll_upper
#print axioms totals
#print axioms paid
#print axioms survives_cut
end Guard
