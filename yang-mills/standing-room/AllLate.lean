import Overlaps
/-! Transfer a single failed continuum rate to all later choices on all
sufficiently fine, sufficiently large compatible Wilson lattices. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace StandingRoom
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open BothTurns LastSignal LongClock YM.Mosco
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
local notation "F" => (fun i => score D sa nn (x i))

variable (z : ℕ → ∀ i, series i)
    (matchAt : ∀ j, ∃ b, Tendsto (see B (z j) 1) resolution (𝓝 b) ∧
      ∀ n, Tendsto (see B (z j) (2*(n+1))) resolution (𝓝 (raw D sa nn (x j) n)))


local notation "Gap" => ContinuumSpectralConclusion D sa S Ω

theorem small_rate (b : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ t : ℝ, 0 < t ∧ 1-e^2 < (q t)^b := by
  have ct : Continuous (fun t => (q t)^b) := by unfold q;fun_prop
  have lt : 1-e^2 < (q 0)^b := by
    simp only [q,neg_zero,Real.exp_zero,one_pow]
    exact sub_lt_self _ (sq_pos_of_pos he)
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (h.and ((ct.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).eventually
    (lt_mem_nhds lt))).exists

theorem enough_time {t : ℝ} (b : ℕ) {e : ℝ} (he : 2*t*b < e^2) :
    1-e^2 < (q t)^b := by
  rw [q,← Real.exp_nat_mul,← Real.exp_nat_mul]
  apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
  push_cast
  linarith only [he]

include unit inv total nz matchAt
theorem lose {m : ℝ} (hm : 0 < m) (bad : ¬ Gap m) :
    ∃ N, ∀ᶠ i in resolution, ∀ n ≥ N, slow B z i n (q m) := by
  have fail := mt (all_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ m hm).mpr bad
  have e := vanishing_error (q_pos m)
  exact uniform_failure (fun i => shape D sa nn (x i)) (board_shape B z)
    (board_limit B D sa nn x z matchAt) LastSignal.returns
    (fun i => exact_screen _ (board_shape B z i)) (q_pos m) e e fail

theorem one_rate (b : ℕ) {e m : ℝ} (he : 0 < e) (hm : 0 < m)
    (margin : 1-e^2 < (q m)^b)
    (often : Cofinal resolution (fun i n => Contact B z i n b e)) :
    Gap m := by
  by_contra bad
  obtain ⟨N,late⟩ := lose B D sa nn x Ω unit inv total nz z matchAt hm bad
  obtain ⟨i,⟨n,hn,hit⟩,all⟩ := ((often N).and_eventually late).exists
  exact apart B z i n b (q_pos m) he margin (all n hn) hit

theorem exchange (b : ℕ) {e : ℝ} (he : 0 < e)
    (often : Cofinal resolution (fun i n => Contact B z i n b e)) :
    ∃ m : ℝ, 0 < m ∧ ∀ N, m ≤ rate F N := by
  obtain ⟨m,hm,ht⟩ := small_rate b he
  exact ⟨m,hm,(exact_remaining D sa nn x Ω unit inv total nz hm).mp
    (one_rate B D sa nn x Ω unit inv total nz z matchAt b he hm ht often)⟩

theorem all_frozen (none : ¬ ∃ t : ℝ, 0 < t ∧ Gap t)
    (b : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ N, ∀ᶠ i in resolution, ∀ n ≥ N,
      0 < ‖chosen B z i n‖ ∧
        ‖chosen B z i n-wait B i b (chosen B z i n)‖ < e*‖chosen B z i n‖ := by
  obtain ⟨m,hm,ht⟩ := small_rate b he
  obtain ⟨N,late⟩ := lose B D sa nn x Ω unit inv total nz z matchAt hm
    (fun yes => none ⟨_,hm,yes⟩)
  refine ⟨N,late.mono fun i h n hn =>
    ⟨?_,movement B z i n b (q_pos m) he ht (h n hn)⟩⟩
  exact norm_pos_iff.mpr (fun zero => by
    have p := (future B z i n (q_pos m) (h n hn) b).1
    simp [zero] at p)

#print axioms small_rate
#print axioms enough_time
#print axioms lose
#print axioms one_rate
#print axioms exchange
#print axioms all_frozen
end StandingRoom
