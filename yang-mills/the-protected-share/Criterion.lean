import Erase
import Bridge
/-! Eliminate masks and the turn search from the criterion for one
maximal protected row, at a fixed depth and for the chosen component. -/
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

variable {v : series i} {n : ℕ}

def Reading.deleted (a : Reading B i n v) := worst B a.F a.b / ‖v‖^2

theorem erasure_ratio (bn : Budget (allowed u i) n) (a : Reading B i n v) :
    a.deleted B ≤ K u i n * a.relative B ∧ a.relative B ≤ H u i * a.deleted B := by
  obtain ⟨e,h⟩ := erase_bounds B bn a
  unfold Reading.deleted Reading.relative
  rw [← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right e (sq_nonneg _),div_le_div_of_nonneg_right h (sq_nonneg _)⟩

theorem criterion (l : ℕ) (hn : 0 < n) (bn : ∀ V, Budget (allowed u (l,V)) n)
    (V : ℕ → ℕ) (f : ∀ k : ℕ, ℕ → series (l,V k))
    (a : ∀ k t, Reading B (l,V k) n (f k t)) :
    HasFloor (fun k t => (a k t).deleted B) ↔ HasFloor (fun k t => (a k t).share B) := by
  apply by_erasure _ (fun k t => (a k t).relative B) _
    (K:=K u (l,0) n) (H:=H u (l,0)) (L:=H u (l,0)*L u (l,0)) (R:=L u (l,0)*2*K u (l,0) n)
  · unfold K contrast; positivity
  · unfold H contrast; positivity
  · unfold H L contrast; positivity
  · unfold L K contrast; positivity
  · exact fun k t => erasure_ratio B (bn (V k)) (a k t)
  · exact fun k t => normal B (a k t) hn

theorem nearby {F : C(Config i,ℂ)} {b : Bool}
    (p : Plan i (beta u i)) (r : Rows i) (j : Edge i) {t : ℝ}
    (ht : 0 ≤ t) (ok : t * rowMass B r j ≤ |signed B F b p r j|) :
    t^2 * rowMass B r j ≤ H u i * missing B F b j :=
  (strong_row ht ok (square_test B F b p r j)).trans (delta_le B F b j (p.rot j))

theorem subset_bound {F : C(Config i,ℂ)} {b : Bool} (p : Plan i (beta u i)) (r : Rows i)
    (s : Finset (Edge i)) {t : ℝ} (ht : 0 ≤ t)
    (ok : ∀ j ∈ s, t * rowMass B r j ≤ |signed B F b p r j|) :
    t^2 * (∑ j ∈ s, rowMass B r j) ≤ H u i * ∑ j ∈ s, missing B F b j := by
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => nearby B p r j ht (ok j hj)

theorem pays_if_missing (bn : Budget (allowed u i) n) (hn : 0 < n) (a : Reading B i n v) :
    worst B a.F a.b / (K u i n * contrast u i) ≤ RareResponse.reading B i a.p a.F := by
  rw [div_mul_eq_div_div]
  have k : 0 < K u i n := by unfold K contrast;positivity
  have le : worst B a.F a.b / K u i n ≤ a.partSize B :=
    (div_le_iff₀ k).mpr ((erase_bounds B bn a).1.trans_eq (mul_comm _ _))
  exact (div_le_div_of_nonneg_right le (Real.exp_pos _).le).trans (paid B a.ok.top)

#print axioms erasure_ratio
#print axioms criterion
#print axioms nearby
#print axioms subset_bound
#print axioms pays_if_missing
end Guard
