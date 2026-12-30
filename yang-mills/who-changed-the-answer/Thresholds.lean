import BoxPrice
/-! Row-by-row test at every future delay, with the original nested order. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool
open AfterStep
namespace Listening
open AllAtOnce
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
open Real (exp exp_pos log)
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
local notation "S" => heatFlow D sa nn
variable (x : ℕ → H) (Ω : H) (unique : D.ker = ℂ ∙ Ω) (unit : ‖Ω‖ = 1) (inv : Ω ∈ D.ker)
    (total : closure (↑(Submodule.span ℂ (Set.range x)) : Set H) = ↑(ℂ ∙ Ω)ᗮ)
    (nz : ∀ i, x i ≠ 0)
local notation "F" => (fun i => LastSignal.score D sa nn (x i))

variable (z : ℕ → ∀ i, series i)
    (matchAt : ∀ j, ∃ b, Tendsto (see B (z j) 1) resolution (𝓝 b) ∧
      ∀ n, Tendsto (see B (z j) (2*(n+1))) resolution (𝓝 (LastSignal.raw D sa nn (x j) n)))



include unique unit inv total nz matchAt in
theorem separate_suffices {c d : ℝ} (hc : 0 ≤ c) (lt : c < 1) (hd : 0 < d)
    (cond : Late (fun i j n e => Survives B z i j n c → Audible B z i j n e) d) :
    Common B z := by
  apply slow_delay B D sa nn x Ω unique unit inv total nz z matchAt hc lt hd
  exact transport cond fun _ _ _ h live => audible_delay B z (h live)

include unique unit inv total nz matchAt in
theorem every_threshold (no : ¬ Common B z) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ᶠ i in resolution,
    ∀ v ∈ Submodule.span ℂ ({wait B i 1 (chosen B z i j),
      wait B i 1 (chosen B z i n)} : Set (series i)), v ≠ 0 →
      ∀ (t : ℕ) (ψ : C(Config i,ℂ)) (p : Plan i (beta u i)),
        Represents B i (((LongClock.trans B i)^t) v) ψ →
        ∀ (b : Bool) (r : Rows i), Ready B ψ b p r → ∀ θ : ℝ, 0 < θ →
        θ^2 * retainedCost B ψ b p r θ < d*mesh A i*‖((LongClock.trans B i)^t) v‖^2 := by
  have q := silent_at_every_delay B D sa nn x Ω unique unit inv total nz z matchAt no hd
  filter_upwards [q] with j hj
  filter_upwards [hj] with n hn
  filter_upwards [hn] with i hi
  intro v mem nz t ψ p id b r ok θ pos
  exact (no_cancellation B ok pos.le).trans_lt (hi v mem nz t ψ p id)

#print axioms separate_suffices
#print axioms every_threshold
end Listening
