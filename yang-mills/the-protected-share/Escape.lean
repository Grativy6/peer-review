import Criterion
import Tail
/-! Use a single-link prediction loss as a sufficient delayed test. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool
open AfterStep SiteFloor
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




def LossAt (i : ℕ × ℕ) (j k : ℕ) (d : ℝ) :=
  ∃ w, OnPlane B z i j k w ∧ ∃ (t n : ℕ) (a : Reading B i n (((LongClock.trans B i)^t) w)),
    0 < n ∧ Budget (allowed u i) n ∧
    d * mesh A i * ‖((LongClock.trans B i)^t) w‖^2 * (K u i n * contrast u i)
      ≤ worst B a.F a.b

theorem loss_delay {i : ℕ × ℕ} {j k : ℕ} {d : ℝ} (h : LossAt B z i j k d) :
    Delayed B z i j k d := by
  obtain ⟨w,⟨mem,nz,_⟩,t,n,a,hn,bn,lo⟩ := h
  refine ⟨w,mem,nz,t,a.F,a.p,a.id,?_⟩
  apply le_trans _ (pays_if_missing B bn hn a)
  exact (le_div_iff₀ (by unfold K contrast; positivity)).mpr lo

include unique unit inv total nz matchAt in
theorem enough {c d : ℝ} (hc : 0 ≤ c) (lt : c < 1) (hd : 0 < d)
    (cond : Late (fun i j k e => Survives B z i j k c → LossAt B z i j k e) d) :
    Common B z := by
  apply slow_delay B D sa nn x Ω unique unit inv total nz z matchAt hc lt hd
  exact transport cond fun _ _ _ h live => loss_delay B z (h live)

#print axioms loss_delay
#print axioms enough
end Guard
