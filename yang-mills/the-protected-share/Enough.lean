import Mesh
import SumRate
/-! The original mass threshold can use all protected rows, with no
requirement on the signs of different correlations. -/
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


theorem pack {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)} {r : Rows i}
    (ok : Ready B F b p r) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 0 < k) :
    t^2 * kept B F b p r t ≤ factor u i k * RareResponse.reading B i p F := by
  unfold kept RareResponse.reading
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have pay := toll_payment B F b p r ok j
  have trial (z : ℝ) :
      2*z*signed B F b p r j - z^2 * Listening.toll B p r j ≤ raw B F p j := by
    simpa only [mul_one] using pay z
  have fp : 0 < factor u i k := Real.exp_pos _
  unfold Separate.retained
  split
  · next hi => exact row_bill fp (toll_small B hk p r j) trial ht hi
  · rw [mul_zero]
    exact mul_nonneg fp.le (show 0 ≤ raw B F p j by simpa using trial 0)

variable (z : ℕ → ∀ i, series i)
def Strong (ρ : ℝ) (i : ℕ × ℕ) (j n : ℕ) (d : ℝ) :=
  ∃ w, OnPlane B z i j n w ∧ ∃ (t : ℕ) (F : C(Config i,ℂ))
    (b : Bool) (p : Plan i (beta u i)) (r : Rows i) (θ : ℝ),
    let y := ((LongClock.trans B i)^t) w
    Represents B i y F ∧ Ready B F b p r ∧ 0 ≤ θ ∧
    d*ρ^i.1*‖y‖^2 ≤ θ^2*kept B F b p r θ

theorem to_delayed {j n k : ℕ} (hk : 0 < k) {ρ d : ℝ} (hd : 0 < d)
    (cheap : mesh A i * factor u i k ≤ ρ^i.1)
    (hit : Strong B z ρ i j n d) : Delayed B z i j n d := by
  obtain ⟨w,⟨mem,nz,_⟩,t,F,b,p,r,θ,id,ok,hθ,le⟩ := hit
  refine ⟨w,mem,nz,t,F,p,id,?_⟩
  apply reaches (show 0 < factor u i k from Real.exp_pos _) (pack B ok hθ hk)
  apply le_trans _ le
  linarith only [mul_le_mul_of_nonneg_left cheap
    (show 0 ≤ d*‖((LongClock.trans B i)^t) w‖^2 by positivity)]

theorem late_conversion {b₀ : ℝ} (ha : 0 < A) (running : PhysicalRunning 2 A b₀ u)
    {ρ d : ℝ} (hr : 1/2 < ρ) (hd : 0 < d) (hits : Late (Strong B z ρ) d) :
    Late (Delayed B z) d := by
  obtain ⟨k,hk,cheap⟩ := inexpensive ha running hr
  have fine : ∀ᶠ i in resolution, mesh A i * factor u i k ≤ ρ^i.1 := by
    apply (nested _).mpr
    filter_upwards [cheap] with l hl
    exact Filter.Eventually.of_forall fun V => hl V
  apply hits.mono
  intro j hj
  apply hj.mono
  rintro n ⟨jn,good⟩
  exact ⟨jn,(good.and_eventually fine).mono fun i h => to_delayed B z hk hd h.2 h.1⟩

#print axioms pack
#print axioms to_delayed
#print axioms late_conversion
end Guard
