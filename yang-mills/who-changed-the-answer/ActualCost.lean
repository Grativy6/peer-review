import Listening
/-! Price the row at its true shifted cost, instead of the largest
density contrast allowed anywhere on a link. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
open SiteFloor
open AfterStep Separate
namespace Listening
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i

def toll (p : Plan i (beta u i)) (r : Rows i) (j : Edge i) :=
  (∫ x, costWeight (weight (wave B i)) (AllAtOnce.turn j (p.rot j)) (Real.exp 1) x *
    (r j x)^2 ∂ν) / AllAtOnce.price

def retainedCost (F : C(Config i,ℂ)) (b : Bool) (p : Plan i (beta u i)) (r : Rows i) (t : ℝ) :=
  ∑ j : Edge i, retained t (toll B p r j) (signed B F b p r j)

theorem toll_lower (p : Plan i (beta u i)) (r : Rows i) (j : Edge i) :
    rowMass B r j ≤ (1+Real.exp 1) * toll B p r j := by
  let h := AllAtOnce.turn j (p.rot j)
  let w := weight (wave B i)
  have wc' := wc (wave B i)
  unfold toll rowMass readingSize
  rw [← mul_div_assoc,le_div_iff₀ price_pos,← integral_mul_const,← integral_const_mul]
  have ct := (r j).continuous
  apply integral_mono (int ν (by fun_prop)) (int ν (by unfold costWeight; fun_prop))
  intro x
  change w x * (r j x)^2 * AllAtOnce.price ≤
    (1+Real.exp 1) * (costWeight w h (Real.exp 1) x * (r j x)^2)
  have p₀ : 0 ≤ w (h⁻¹*x) := (wpos _ _ ((B.d (cell i)).pos _)).le
  unfold costWeight AllAtOnce.price
  linarith only [show 0 ≤ (1+Real.exp 1)^2 * Real.exp 1 * w (h⁻¹*x) * (r j x)^2 by positivity]

theorem toll_nonneg (p : Plan i (beta u i)) (r : Rows i) (j : Edge i) :
    0 ≤ toll B p r j := by
  have m : 0 ≤ rowMass B r j := integral_nonneg fun x =>
    mul_nonneg (wpos _ x ((B.d (cell i)).pos x)).le (sq_nonneg _)
  exact nonneg_of_mul_nonneg_right (m.trans (toll_lower B p r j)) (by positivity)

theorem toll_payment (F : C(Config i,ℂ)) (b : Bool) (p : Plan i (beta u i)) (r : Rows i)
    (ok : Ready B F b p r) (j : Edge i) :
    Separate.Pays 1 (toll B p r j) (signed B F b p r j) (raw B F p j) := by
  intro k
  let h := AllAtOnce.turn j (p.rot j)
  let w := weight (wave B i)
  have cw : Continuous w := wc _
  have cq : Continuous (costWeight w h (Real.exp 1)) := by unfold costWeight;fun_prop
  have wp x : 0 < w x := wpos (wave B i) x ((B.d (cell i)).pos x)
  have qp (x) : 0 < costWeight w h (Real.exp 1) x :=
    mul_pos (by positivity) (add_pos (wp _) (mul_pos (Real.exp_pos _) (wp _)))
  have cd : Continuous (Pool.diff (wave B i) h (part F b)) := by
    have := wc (wave B i); unfold Pool.diff; fun_prop
  have t := AfterStep.lower ν (p.turns j) cq qp cd (r j).continuous (ok j).1 price_pos k
  have nn (l : Config i → ℝ) : 0 ≤ rowValue ν (wave B i) (Real.exp 1) h (p.turns j) l :=
    integral_nonneg fun x => div_nonneg (sq_nonneg _) (avg_pos _ cq qp x).le
  unfold signed toll
  rw [Pool.response,mul_one,← mul_div_assoc]
  rw [div_mul_eq_mul_div] at t
  apply t.trans
  apply mul_le_mul_of_nonneg_left _ price_pos.le
  unfold RareResponse.value
  cases b
  · exact le_add_of_nonneg_left (nn _)
  · exact le_add_of_nonneg_right (nn _)

theorem no_cancellation {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)} {r : Rows i}
    (ok : Ready B F b p r) {t : ℝ} (ht : 0 ≤ t) :
    t^2 * retainedCost B F b p r t ≤ RareResponse.reading B i p F := by
  unfold retainedCost RareResponse.reading
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact (Separate.row_kept zero_lt_one (toll_nonneg B p r j)
    (toll_payment B F b p r ok j) ht).trans_eq (one_mul _)

#print axioms toll_lower
#print axioms toll_nonneg
#print axioms toll_payment
#print axioms no_cancellation
end Listening
