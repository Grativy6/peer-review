import Seats
/-! The criterion can allow an arbitrary fixed number of exceptions.
Every prescribed finite schedule uses the same test across refinements. -/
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


def Uniform := ∃ t : ℝ, 0 < t ∧ ∀ N, t ≤ rate F N

include unit inv total nz in
theorem uniform_iff :
    Uniform D sa nn x ↔ ∃ m : ℝ, 0 < m ∧ ContinuumSpectralConclusion D sa S Ω m := by
  constructor
  · rintro ⟨m,hm,u⟩
    exact ⟨m,hm,(exact_remaining D sa nn x Ω unit inv total nz hm).mpr u⟩
  rintro ⟨m,hm,g⟩
  exact ⟨m,hm,(exact_remaining D sa nn x Ω unit inv total nz hm).mp g⟩

include unit inv total nz matchAt
theorem empties {m : ℝ} (hm : 0 < m) (g : ContinuumSpectralConclusion D sa S Ω m)
    (b : ℕ) (small : (q m)^b < 1/4) (n : ℕ) :
    ∀ᶠ i in resolution, ¬ Filled B z i b (1/2) n := by
  have caps := (all_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ m hm).mp g
  have shrinks (j : ℕ) : ∀ᶠ i in resolution,
      arrival B (z j) (n+1+b) i < (1/4) * arrival B (z j) (n+1) i := by
    have h := (cap_iff D sa nn _ m).mp (caps j)
    have live : 0 < raw D sa nn (x j) (n+1) :=
      FirstPositive.heat_pos D sa nn _ (nz j) _ (clock _).le
    have bd (k : ℕ) : raw D sa nn (x j) (n+1+k) ≤
        q m ^ k * raw D sa nn (x j) (n+1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ',mul_assoc]
        exact (h (n+1+k)).trans (mul_le_mul_of_nonneg_left ih (q_pos m).le)
    exact (matched B D sa nn x z matchAt j (n+1+b)).eventually_lt
      ((matched B D sa nn x z matchAt j (n+1)).const_mul _)
      ((bd b).trans_lt (mul_lt_mul_of_pos_right small live))
  have f : ∀ᶠ i in resolution, ∀ j ≤ n,
      arrival B (z j) (n+1+b) i < (1/4)*arrival B (z j) (n+1) i :=
    (eventually_all_finite (Set.finite_Iic n)).mpr fun j _ => shrinks j
  filter_upwards [f] with i tail
  intro full
  have a : ‖wait B i b (chosen B z i n)‖ < (1/2)*‖chosen B z i n‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,wait_return,raw_chosen,show ((1:ℝ)/2)^2=1/4 by norm_num]
    exact tail _ (enters B z i n)
  have t := norm_sub_norm_le (chosen B z i n) (wait B i b (chosen B z i n))
  linarith only [a,t,full.2]

theorem bounded_seats (r : ℕ) (hr : 0 < r) {c : ℝ} (hc : 0 < c)
    (uniq : D.ker = ℂ ∙ Ω) :
    Uniform D sa nn x ↔ ∃ b, Limited B z b r (1/2) c := by
  constructor
  · intro uniform
    obtain ⟨m,hm,g⟩ := (uniform_iff D sa nn x Ω unit inv total nz).mp uniform
    have lt : q m < 1 := by simpa [q] using (show (exp (-m))^2 < 1 by
      rw [sq,← Real.exp_add,Real.exp_lt_one_iff];linarith)
    obtain ⟨b,hb⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (q_pos m).le lt).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))).exists
    refine ⟨b,?_⟩
    intro ages card
    obtain ⟨n,hn⟩ := Finset.card_pos.mp (card.symm ▸ hr : 0 < ages.card)
    have : resolution.NeBot := nonempty_resolution
    exact ((empties B D sa nn x Ω unit inv total nz z matchAt hm g b hb n).mono
      (fun i empty (busy : Crowd B z i b (1/2) c ages) => empty (busy.1 n hn))).frequently
  rintro ⟨b,limited⟩
  exact capacity B D sa nn x Ω uniq unit inv total nz z matchAt
    (by norm_num : (0:ℝ)<1/2) hc limited

#print axioms uniform_iff
#print axioms empties
#print axioms bounded_seats
end StandingRoom
