import Choir
/-! One moving combination is enough. The linear coefficients may be
chosen separately on each lattice, even after looking at the winners. -/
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


def OneMoves (i : ℕ × ℕ) (b : ℕ) (s : Finset ℕ) :=
  ∃ v ∈ combinations B z i s, (1/2)*‖v‖ ≤ ‖v-wait B i b v‖ ∧ 0 < ‖v‖

def OnePerList (b r floor : ℕ) :=
  ∀ s : Finset ℕ, s.card = r → (∀ j ∈ s, floor ≤ j) →
    ∃ᶠ i in resolution, OneMoves B z i b s

def BlindSpot (i : ℕ × ℕ) (b r : ℕ) (e : ℝ) (s : Finset ℕ) :=
  ∀ L : series i →ₗ[ℂ] (Fin r → ℂ),
    ∃ v ∈ combinations B z i s, v ≠ 0 ∧ L v = 0 ∧ ‖v-wait B i b v‖ ≤ e*‖v‖

include unique unit inv total nz matchAt
theorem slow_spaces (no : ¬ Uniform D sa nn x) (b floor r : ℕ) (hr : 0 < r)
    {e : ℝ} (he : 0 < e) :
    ∃ s : Finset ℕ, s.card = r ∧ (∀ n ∈ s, floor ≤ n) ∧
      ∀ᶠ i in resolution, Quiet B z i b e s := by
  let c := (2*(r:ℝ))⁻¹
  have p : 0 < c := by unfold c; positivity
  have g := mt (uniform_iff D sa nn x Ω unit inv total nz).mpr no
  obtain ⟨s,k,late,h⟩ := pack B D sa nn x Ω unique unit inv total nz z matchAt
    g b (mul_pos he p) p floor r
  refine ⟨s,k,late,h.mono fun _ crowd => combine B z p he ?_ crowd⟩
  rw [k]
  unfold c
  have pr : 0 < (r:ℝ) := by exact_mod_cast hr
  field_simp
  exact le_rfl

theorem blind (no : ¬ Uniform D sa nn x) (b floor r : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ s : Finset ℕ, s.card = r+1 ∧ (∀ n ∈ s, floor ≤ n) ∧
      ∀ᶠ i in resolution, BlindSpot B z i b r e s := by
  obtain ⟨s,k,l,h⟩ := slow_spaces B D sa nn x Ω unique unit inv total nz z matchAt
    no b floor (r+1) (by omega) he
  exact ⟨s,k,l,h.mono fun i q => missed B z (by omega : r < s.card) q⟩

theorem one_moves_iff (r floor : ℕ) (hr : 0 < r) :
    Uniform D sa nn x ↔ ∃ b, OnePerList B z b r floor := by
  constructor
  · intro yes
    obtain ⟨m,hm,g⟩ := (uniform_iff D sa nn x Ω unit inv total nz).mp yes
    have lt : q m < 1 := by rw [← show q 0 = 1 by simp [q]]; exact strict_q hm
    obtain ⟨b,hb⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (q_pos m).le lt).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))).exists
    refine ⟨b,?_⟩
    intro s size _
    obtain ⟨n,hn⟩ := Finset.card_pos.mp (size.symm ▸ hr : 0 < s.card)
    have : resolution.NeBot := nonempty_resolution
    apply Eventually.frequently
    filter_upwards [empties B D sa nn x Ω unit inv total nz z matchAt hm g b hb n,
      live_at B D sa nn x nz z matchAt n] with i empty live
    have p : 0 < ‖chosen B z i n‖ :=
      norm_pos_iff.mpr (by intro u; simp [u] at live)
    refine ⟨chosen B z i n,Submodule.subset_span ?_,le_of_not_gt (fun h => empty ⟨p,h⟩),p⟩
    exact ⟨⟨n,hn⟩,rfl⟩
  rintro ⟨b,one⟩
  by_contra no
  obtain ⟨s,k,late,h⟩ := slow_spaces B D sa nn x Ω unique unit inv total nz z matchAt
    no b floor r hr (show (0:ℝ)<1/4 by norm_num)
  obtain ⟨i,⟨v,mem,moves,pos⟩,quiet⟩ := ((one s k late).and_eventually h).exists
  linarith only [quiet.2 v mem,moves,pos]

#print axioms slow_spaces
#print axioms blind
#print axioms one_moves_iff
end StandingRoom
