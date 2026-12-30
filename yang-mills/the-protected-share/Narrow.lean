import Enough
/-! The protected set can change with the box, the pair and the future delay. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool
open AfterStep
namespace Guard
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
      ∀ n, Tendsto (see B (z j) (2*(n+1))) resolution (𝓝 (raw D sa nn (x j) n)))




variable {b₀ : ℝ} (ha : 0 < A) (running : PhysicalRunning 2 A b₀ u)
include unique unit inv total nz matchAt ha running in
theorem protected_suffices {ρ c d : ℝ} (hr : 1/2 < ρ) (hc : 0 ≤ c) (lt : c < 1)
    (hd : 0 < d)
    (cond : Late (fun i j n e => Survives B z i j n c → Strong B z ρ i j n e) d) :
    Common B z := by
  by_contra no
  have survive := if_no_common B D sa nn x Ω unique unit inv total nz z matchAt no hc lt
  apply no
  apply AfterStep.common B D sa nn x Ω unique unit inv total nz z matchAt hd
  apply late_conversion B z ha running hr hd
  apply (cond.and_eventually (eventually_curry_iff.mp survive)).mono
  rintro j ⟨hj,sj⟩
  apply (hj.and_eventually (eventually_curry_iff.mp sj)).mono
  rintro n ⟨⟨jn,hn⟩,sn⟩
  exact ⟨jn,(hn.and_eventually sn).mono fun i hi => hi.1 hi.2⟩

include unique unit inv total nz matchAt ha running in
theorem no_rate_tail (no : ¬ Common B z) {ρ d : ℝ} (hr : 1/2 < ρ) (hd : 0 < d) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ᶠ i in resolution,
    ∀ v, OnPlane B z i j n v → ∀ (t : ℕ) (ψ : C(Config i,ℂ)) (b : Bool)
      (p : Plan i (beta u i)) (r : Rows i),
      Represents B i (((LongClock.trans B i)^t) v) ψ → Ready B ψ b p r →
      ∀ θ : ℝ, 0 ≤ θ →
      θ^2 * Listening.kept B ψ b p r θ < d * ρ^i.1 * ‖((LongClock.trans B i)^t) v‖^2 := by
  have h : ¬ Late (Strong B z ρ) d := fun h => no
    (AfterStep.common B D sa nn x Ω unique unit inv total nz z matchAt hd
      (late_conversion B z ha running hr hd h))
  unfold Late at h
  filter_upwards [not_frequently.mp h] with j fail
  filter_upwards [not_frequently.mp fail,eventually_gt_atTop j] with n nope gt
  filter_upwards [not_frequently.mp (fun e => nope ⟨gt,e⟩ :
    ¬ ∃ᶠ i in resolution, Strong B z ρ i j n d)] with i low
  intro v on t ψ b p r rep ok θ pos
  exact lt_of_not_ge fun le => low ⟨v,on,t,ψ,b,p,r,θ,rep,ok,pos,le⟩

open YM.Joint YM.Reflection YM.Ordered YM.RealTime
variable (U : R4 → H ≃ₗᵢ[ℂ] H)
    (add : ∀ a b y, U (a+b) y = U a (U b y))
    (clockU : ∀ t y, U (timeVector t) y = flow D sa t y)
    (boost : Boosts U)


include unique unit inv total nz matchAt add clockU boost ha running in
theorem protected_threshold {ρ d : ℝ} (hr : 1/2 < ρ) (hd : 0 < d)
    (test : Late (Strong B z ρ) d) :
    ContinuumSpectralConclusion D sa S Ω (rateOf d) ∧ ∀ N, rateOf d ≤ rate F N :=
  delayed_threshold B D sa nn x Ω unique unit inv total nz z matchAt U add clockU boost
    hd (late_conversion B z ha running hr hd test)

#print axioms protected_suffices
#print axioms no_rate_tail
#print axioms protected_threshold
end Guard
