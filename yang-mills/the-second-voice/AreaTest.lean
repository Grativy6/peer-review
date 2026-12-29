import Area
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace SecondVoice
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open StandingRoom BothTurns LastSignal LongClock YM.Mosco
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



def shrunk (i : ℕ × ℕ) (j n : ℕ) (c : ℝ) :=
  let y := chosen B z i j
  let w := chosen B z i n
  0 < area2 y w ∧ area2 (wait B i 1 y) (wait B i 1 w) ≤ c^2 * area2 y w

def reads (c : ℝ) :=
  ∃ᶠ j in atTop, ∃ᶠ n in atTop, j < n ∧ ∃ᶠ i in resolution, shrunk B z i j n c

theorem bridge (i : ℕ × ℕ) (j n : ℕ) {c : ℝ} (hc : 0 < c)
    (h : shrunk B z i j n c) : block B z i j n c := by
  let y := chosen B z i j
  let w := chosen B z i n
  let P := (wait B i 1).toLinearMap
  have flat : 0 < area2 y w := h.1
  by_cases a : ‖P y‖^2 ≤ c*‖y‖^2
  · have ny : y ≠ 0 := by intro z; simp [z,area2] at flat
    exact ⟨y,Submodule.subset_span (by simp [y]),ny,a⟩
  refine ⟨cut P y w,?_,area_reply P y w hc flat h.2 (lt_of_not_ge a)⟩
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [w])))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [y])))

theorem to_series {c : ℝ} (hc : 0 < c) (test : reads B z c) : seriesTest B z c :=
  test.mono fun j hl => hl.mono fun n t => ⟨t.1,t.2.mono fun i h => bridge B z i j n hc h⟩

include total nz unique unit inv matchAt in
theorem first_answer {c : ℝ} (hc : 0 < c) (lt : c < 1) (h : reads B z c) : Common B z :=
  (common_iff B D sa nn x Ω unit inv total nz z matchAt).mpr
    (block_common B D sa nn x Ω unique unit inv total nz z matchAt lt (to_series B z hc h))

open YM.Joint YM.Reflection YM.Ordered YM.RealTime
variable (U : R4 → H ≃ₗᵢ[ℂ] H)
    (add : ∀ a b y, U (a+b) y = U a (U b y))
    (clockU : ∀ t y, U (timeVector t) y = flow D sa t y)
    (boost : Boosts U)

include unit inv total unique nz matchAt add clockU boost in
theorem lower_bound {c : ℝ} (hc : 0 < c) (lt : c < 1) (h : reads B z c) :
    (∀ N, -log c/2 ≤ rate F N) ∧
    ∀ d : ℝ, 0 < d → d < -log c → ∀ j n, ∀ᶠ i in resolution, can B z d i j n := by
  have hm : 0 < -log c/2 := div_pos (neg_pos.mpr (Real.log_neg hc lt)) (by norm_num)
  have eq : q (-log c/2) = c := by
    rw [q,sq,← Real.exp_add,show -(-log c/2) + -(-log c/2) = log c by ring,Real.exp_log hc]
  have pass := to_series B z hc h
  have b := common_lower B D sa nn x Ω unique unit inv total nz z matchAt
    U add clockU boost hm (eq.symm ▸ pass)
  exact ⟨b.1,fun _ hd low => b.2 _ hd (by linarith only [low])⟩

#print axioms bridge
#print axioms to_series
#print axioms first_answer
#print axioms lower_bound
end SecondVoice
