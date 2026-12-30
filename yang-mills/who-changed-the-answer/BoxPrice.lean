import ActualCost
import Shares
/-! A growing volume would have to lose its response inside the rows,
not just in a signed sum of different rows. -/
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

def fullCost (p : Plan i (beta u i)) (r : Rows i) :=
  ∑ j : Edge i, toll B p r j

theorem cost_size (p : Plan i (beta u i)) (r : Rows i) :
    size B r ≤ (1+Real.exp 1)*fullCost B p r := by
  unfold fullCost
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => toll_lower B p r j

theorem component_loss {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)} {r : Rows i}
    (ok : Ready B F b p r) {a t E ε : ℝ} (ha : 0 < a) (he : 0 < E)
    (large : a*E ≤ fullCost B p r) (ht : 0 < t) (hp : 0 < ε)
    (small : RareResponse.reading B i p F < ε*t^2*a*E) :
    retainedCost B F b p r t / fullCost B p r < ε :=
  Separate.local_floor ht ha he large (no_cancellation B ok ht.le) ε hp small

theorem all_boxes_separately (l : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ V : ℕ, evenSite (l,V) →
      ∀ (z : ℕ → ∀ i, series i) (j n : ℕ), 0 < startArea B z (l,V) j n →
      ∃ v, OnPlane B z (l,V) j n v ∧ ∀ t : ℕ,
      let y := ((LongClock.trans B (l,V))^t) v
      0 < ‖y‖^2 ∧ ∃ (F : C(Config (l,V),ℂ)) (b : Bool) (p : Plan (l,V) (beta u (l,V)))
        (r : Rows (l,V)), Represents B (l,V) y F ∧ Ready B F b p r ∧
        a * ‖y‖^2 ≤ fullCost B p r ∧
        ∀ θ ε : ℝ, 0 < θ → 0 < ε → RareResponse.reading B (l,V) p F <
          ε*θ^2*a*‖y‖^2 →
          retainedCost B F b p r θ / fullCost B p r < ε := by
  obtain ⟨α,ha,h⟩ := AfterStep.all_boxes B l
  let a := α/(1+Real.exp 1)
  have ap : 0 < a := by unfold a; positivity
  refine ⟨a,ap,?_⟩
  intro V ev z j n pos
  obtain ⟨v,on,seriesAll⟩ := h V ev z j n pos
  refine ⟨v,on,?_⟩
  intro t y
  obtain ⟨nz,F,b,p,r,id,ok,large,_⟩ := seriesAll t
  have enough : a*‖y‖^2 ≤ fullCost B p r := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),mul_comm (fullCost _ _ _)]
    exact large.trans (cost_size B p r)
  exact ⟨nz,F,b,p,r,id,ok,enough,fun _ _ ht hp =>
    component_loss B ok ap nz enough ht hp⟩

variable (z : ℕ → ∀ i, series i)
def Audible (i : ℕ × ℕ) (j n : ℕ) (d : ℝ) :=
  ∃ v, OnPlane B z i j n v ∧ ∃ (t : ℕ) (F : C(Config i,ℂ))
    (b : Bool) (p : Plan i (beta u i)) (r : Rows i) (θ : ℝ),
    let y := ((LongClock.trans B i)^t) v
    Represents B i y F ∧ Ready B F b p r ∧ 0 < θ ∧
    d * mesh A i * ‖y‖^2 ≤ θ^2 * retainedCost B F b p r θ

theorem audible_delay {j n : ℕ} {d : ℝ} (hit : Audible B z i j n d) :
    Delayed B z i j n d := by
  obtain ⟨v,⟨mem,nz,_⟩,t,F,b,p,r,θ,id,ok,ht,le⟩ := hit
  exact ⟨v,mem,nz,t,F,p,id,le.trans (no_cancellation B ok ht.le)⟩

#print axioms cost_size
#print axioms component_loss
#print axioms all_boxes_separately
#print axioms audible_delay
end Listening
