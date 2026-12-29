import TwoOrders
/-! Even after exact centering, arbitrary finite linear sensors can
simultaneously miss a genuinely slow nonzero combination. -/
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


def Invisible (i : ℕ × ℕ) (s : Finset ℕ) (r b : ℕ) (e t : ℝ) :=
  ∀ L : series i →ₗ[ℂ] (Fin r → ℂ), ∃ v ∈ combinations B z i s,
    v ≠ 0 ∧ inner ℂ (vac B i) v = 0 ∧ L v = 0 ∧
    ‖v-wait B i b v‖ ≤ e*‖v‖ ∧ cost B i v ≤ t*mesh A i*‖v‖^2

theorem hide {i : ℕ × ℕ} {b r : ℕ} {e t : ℝ} {s : Finset ℕ}
    (dim : r+1 < s.card) (quiet : Quiet B z i b e s)
    (slow : ∀ v ∈ combinations B z i s, cost B i v ≤ t*mesh A i*‖v‖^2) :
    Invisible B z i s r b e t := by
  intro L
  let R : series i →ₗ[ℂ] (Fin (r+1) → ℂ) :=
    LinearMap.pi (Fin.cases (motive:=fun _ => series i →ₗ[ℂ] ℂ)
      (innerSL ℂ (vac B i)).toLinearMap (fun j => (LinearMap.proj j).comp L))
  obtain ⟨v,mem,nz,zero,fixed⟩ := missed B z dim quiet R
  refine ⟨v,mem,nz,?_,?_,fixed,slow _ mem⟩
  · simpa [R] using congrFun zero 0
  · ext j
    simpa [R] using congrFun zero j.succ

include unique unit inv total nz matchAt in
theorem all_sensors (no : ¬ Common B z) (r floor b : ℕ)
    {e t : ℝ} (he : 0 < e) (ht : 0 < t) :
    ∃ s : Finset ℕ, s.card = r+2 ∧ (∀ n ∈ s, floor ≤ n) ∧
      ∀ᶠ i in resolution, Invisible B z i s r b e t := by
  have bad := mt (common_iff B D sa nn x Ω unit inv total nz z matchAt).mpr no
  obtain ⟨s,k,l,h⟩ := many_slow B D sa nn x Ω unique unit inv total nz z matchAt
    bad (r+2) floor b (by omega) ht he
  exact ⟨s,k,l,h.mono fun _ p => hide B z (by omega : r+1<s.card) p.1 p.2⟩

#print axioms hide
#print axioms all_sensors
end StandingRoom
