import Tail
import Rows
/-! Each row can be tested with its own signed multiplier.
Adapt the local cost calculation in After Any Step, Alignment.row_bound. -/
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

def rowMass (r : Rows i) (j : Edge i) :=
  readingSize ν (weight (wave B i)) (r j)
def signed (F : C(Config i,ℂ)) (b : Bool) (p : Plan i (beta u i)) (r : Rows i) (j : Edge i) :=
  swing ν (wave B i) (r j) (AllAtOnce.turn j (p.rot j)) (part F b)
def raw (F : C(Config i,ℂ)) (p : Plan i (beta u i)) (j : Edge i) :=
  AllAtOnce.price * value ν (wave B i) (Real.exp 1)
    (AllAtOnce.turn j (p.rot j)) (p.turns j) F

def kept (F : C(Config i,ℂ)) (b : Bool) (p : Plan i (beta u i)) (r : Rows i) (t : ℝ) :=
  ∑ j : Edge i, retained t (rowMass B r j) (signed B F b p r j)

theorem local_payment (F : C(Config i,ℂ)) (b : Bool) (p : Plan i (beta u i)) (r : Rows i)
    (ok : Ready B F b p r) (j : Edge i) :
    Separate.Pays (contrast u i) (rowMass B r j) (signed B F b p r j) (raw B F p j) := by
  intro k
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

theorem good_rows {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)} {r : Rows i}
    (ok : Ready B F b p r) {t : ℝ} (ht : 0 ≤ t) :
    t^2 * kept B F b p r t ≤ contrast u i * RareResponse.reading B i p F := by
  unfold kept RareResponse.reading
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact Separate.row_kept (Real.exp_pos _)
    (integral_nonneg fun x => mul_nonneg (wpos _ x ((B.d (cell i)).pos _)).le
      (sq_nonneg _)) (local_payment B F b p r ok j) ht

theorem good_share {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)} {r : Rows i}
    (ok : Ready B F b p r) {t a : ℝ} (ht : 0 ≤ t) (E : ℝ)
    (good : a*E ≤ kept B F b p r t) :
    (t^2*a/contrast u i)*E ≤ RareResponse.reading B i p F :=
  Separate.surviving_share _ _ _ _ _ _ (Real.exp_pos _) good (good_rows B ok ht)

theorem within_rows {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)} {r : Rows i}
    (ok : Ready B F b p r) {t a E : ℝ} (ht : 0 < t)
    (low : RareResponse.reading B i p F < (t^2*a/contrast u i)*E) :
    kept B F b p r t < a*E :=
  Separate.necessary (Real.exp_pos _) (good_rows B ok ht.le) ht low

#print axioms local_payment
#print axioms good_rows
#print axioms good_share
#print axioms within_rows
end Listening
