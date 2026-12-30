import Box
/-! The difference between a row's predicted change and the true change
contributes a signed error. Only the total alignment is needed. -/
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

def correlation (F : C(Config i,ℂ)) (b : Bool) (p : Plan i (beta u i)) (r : Rows i) :=
  ∑ j, swing ν (wave B i) (r j) (AllAtOnce.turn j (p.rot j)) (part F b)

include B in
theorem ratio_one (i : ℕ × ℕ) : 1 ≤ contrast u i := by
  unfold contrast
  exact Real.one_le_exp (mul_nonneg (by norm_num) (B.coupling_pos (cell i)).le)

theorem row_bound (F : C(Config i,ℂ)) (b : Bool) (p : Plan i (beta u i)) (r : Rows i)
    (ok : Ready B F b p r) (k : ℝ) :
    2*k * correlation B F b p r - k^2 * contrast u i * size B r ≤
      RareResponse.reading B i p F := by
  unfold correlation size RareResponse.reading
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let h := AllAtOnce.turn j (p.rot j)
  have invh : h⁻¹ = AllAtOnce.turn j ((p.rot j)⁻¹) := by
    funext l
    by_cases e : l=j <;> simp [h,AllAtOnce.turn,e]
  have bound (x) : weight (wave B i) (h⁻¹*x) ≤ contrast u i * weight (wave B i) x := by
    rw [invh]
    exact one_link B _ _ _
  have t := row_credit ν (p.turns j) (wave B i) (B.d (cell i)).pos h
    (ratio_one B i) bound (part F b).continuous (r j).continuous (ok j).1 k
  have nn (l : Config i → ℝ) :
      0 ≤ rowValue ν (wave B i) (Real.exp 1) h (p.turns j) l := by
    have cw := wc (wave B i)
    have q : Continuous (costWeight (weight (wave B i)) h (Real.exp 1)) := by
      unfold costWeight; fun_prop
    have wp x := wpos (wave B i) x ((B.d (cell i)).pos x)
    have qp (x) : 0 < costWeight (weight (wave B i)) h (Real.exp 1) x :=
      mul_pos (by positivity) (add_pos (wp _) (mul_pos (Real.exp_pos _) (wp _)))
    exact integral_nonneg fun x => div_nonneg (sq_nonneg _) (avg_pos _ q qp x).le
  apply t.trans
  apply mul_le_mul_of_nonneg_left _ price_pos.le
  unfold RareResponse.value
  cases b
  · exact le_add_of_nonneg_left (nn _)
  · exact le_add_of_nonneg_right (nn _)

theorem alignment {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)} {r : Rows i}
    (ok : Ready B F b p r) {t : ℝ} (ht : 0 ≤ t)
    (align : t * size B r ≤ correlation B F b p r) :
    t^2 / contrast u i * size B r ≤ RareResponse.reading B i p F := by
  have nn : 0 ≤ size B r :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun x =>
      mul_nonneg (wpos _ _ ((B.d (cell i)).pos x)).le (sq_nonneg _)
  have h := row_bound B F b p r ok (t/contrast u i)
  rw [mul_assoc ((t / contrast u i)^2)] at h
  simpa only [mul_one] using collect (ratio_one B i) zero_lt_one nn (one_mul (size B r)).le
    align ht le_rfl h

#print axioms ratio_one
#print axioms row_bound
#print axioms alignment
end AfterStep
