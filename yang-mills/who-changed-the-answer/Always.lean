import Clear
/-! Uniform test energy and a strictly positive exact row on the same plan,
at every delay. Do not replace positive by bounded away from zero. -/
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

theorem always_clear (l : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ V : ℕ, evenSite (l,V) →
      ∀ (z : ℕ → ∀ i, series i) (j n : ℕ), 0 < startArea B z (l,V) j n →
      ∃ v, OnPlane B z (l,V) j n v ∧ ∀ t : ℕ,
      let y := ((LongClock.trans B (l,V))^t) v
      0 < ‖y‖^2 ∧ ∃ (F : C(Config (l,V),ℂ)) (b : Bool) (p : Plan (l,V) (beta u (l,V)))
        (r : Rows (l,V)), Represents B (l,V) y F ∧ Ready B F b p r ∧
        a * ‖y‖^2 ≤ size B r ∧ Clear B F b p r ∧
        0 < RareResponse.reading B (l,V) p F ∧
        ∀ θ : ℝ, 0 < θ → θ^2 * retainedCost B F b p r θ ≤ RareResponse.reading B (l,V) p F := by
  obtain ⟨k,hk,budget⟩ := one_budget B l
  let a := AfterStep.scale u (l,0) k
  have ha : 0 < a := by
    unfold a AfterStep.scale contrast
    positivity
  refine ⟨a,ha,?_⟩
  intro V ev z j n pos
  obtain ⟨v,mem,nz,orth,F,id⟩ := centered_endpoint B
    (x:=chosen B z (l,V) j) (y:=chosen B z (l,V) n) pos
  refine ⟨v,⟨mem,nz,orth⟩,?_⟩
  intro t y
  have hy : 0 < ‖y‖^2 := by simpa only [lengthSq,stride,pow_one] using live B nz 1 t
  have ny : y ≠ 0 := fun h => by simp [h] at hy
  have cen : inner ℂ (vac B (l,V)) y = 0 := (persistent B (l,V) t v).trans orth
  obtain ⟨ψ,rep⟩ := represents_later B id 1 t
  simp only [stride,pow_one] at rep
  obtain ⟨b,p,r,ok,yes,sz⟩ := clear_plan B ev hk (budget V) cen rep ny
  exact ⟨hy,ψ,b,p,r,rep,ok,sz,yes,clear_reading B ok yes,fun _ h => no_cancellation B ok h.le⟩

#print axioms always_clear
end Listening
