import WhichVoice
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



def can (d : ℝ) (i : ℕ × ℕ) (j n : ℕ) :=
  mobile (StandingRoom.step B i) (d*mesh A i) (chosen B z i j) (chosen B z i n)

def pairs (start : ℕ) (d : ℝ) :=
  ∀ j ≥ start, ∀ n > j, ∃ᶠ i in resolution, can B z d i j n

theorem at_pair (d : ℝ) (i : ℕ × ℕ) (j n : ℕ) :
    can B z d i j n ↔ Mobile B z i {j,n} d := by
  have h : Set.range (voices B z i {j,n}) = {chosen B z i j,chosen B z i n} := by
    ext w
    constructor
    · rintro ⟨⟨k,h⟩,rfl⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl <;> simp [voices]
    intro e
    rcases e with (rfl|e)
    · exact ⟨⟨j,by simp⟩,rfl⟩
    · exact ⟨⟨n,by simp⟩,(show w = chosen B z i n from e).symm⟩
  unfold can mobile Mobile combinations
  rw [h]
  simp only [wins,deficit,sub_nonpos,cost,norm_pos_iff]

theorem pair_test (start : ℕ) : Test B z 2 start ↔ ∃ d, 0 < d ∧ pairs B z start d := by
  constructor
  · rintro ⟨d,hd,h⟩
    refine ⟨d,hd,fun j hj n hn => ?_⟩
    have q := h {j,n} (Finset.card_eq_two.mpr ⟨j,n,hn.ne,rfl⟩) (by simp [hj,hj.trans hn.le])
    exact q.mono fun i e => (at_pair B z d i j n).mpr e
  rintro ⟨d,hd,p⟩
  refine ⟨d,hd,?_⟩
  intro s card hh
  obtain ⟨j,n,ne,rfl⟩ := Finset.card_eq_two.mp card
  have l := hh j (by simp)
  have r := hh n (by simp)
  rcases lt_or_gt_of_ne ne with h|h
  · exact (p _ l n h).mono fun i hit => (at_pair B z d i j n).mp hit
  rw [Finset.pair_comm]
  exact (p _ r j h).mono fun i hit => (at_pair B z d i n j).mp hit

include unique unit inv total nz matchAt in
theorem existence (start : ℕ) :
    (∃ d, 0 < d ∧ pairs B z start d) ↔ Uniform D sa nn x :=
  (pair_test B z start).symm.trans
    (((one_per_group B D sa nn x Ω unique unit inv total nz z matchAt 2 start
       (by decide)).symm).trans (common_iff B D sa nn x Ω unit inv total nz z matchAt))

#print axioms at_pair
#print axioms pair_test
#print axioms existence
end SecondVoice
