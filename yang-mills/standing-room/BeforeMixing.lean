import SharedTurn
/-!
An explicit rate needs a scale that cannot be made small by cancellation.
The list, coefficients and size can now all vary with the cutoff.
-/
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


def budget (i : ℕ × ℕ) (s : Finset ℕ) (a : ℕ → ℂ) :=
  ∑ n ∈ s, ‖a n‖ * ‖chosen B z i n‖
def mix (i : ℕ × ℕ) (s : Finset ℕ) (a : ℕ → ℂ) :=
  ∑ n ∈ s, a n • chosen B z i n

def Priced (d : ℝ) :=
  ∀ N, ∃ᶠ i in resolution, ∃ (s : Finset ℕ) (a : ℕ → ℂ),
    (∀ n ∈ s, N ≤ n) ∧ 0 < budget B z i s a ∧
      d*mesh A i*(budget B z i s a)^2 ≤ cost B i (mix B z i s a)

theorem promote {d : ℝ} (i : ℕ × ℕ) (n : ℕ)
    (move : d*mesh A i*‖chosen B z i n‖^2 ≤ measured B z i n) :
    Here B z i n (d/2) := by
  apply le_trans _ move
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (-(d/2)*mesh A i)])
    (sq_nonneg _)

theorem one_loud (i : ℕ × ℕ) (s : Finset ℕ) (a : ℕ → ℂ)
    {d : ℝ} (hd : 0 < d) (live : 0 < budget B z i s a)
    (test : d*mesh A i*(budget B z i s a)^2 ≤ cost B i (mix B z i s a)) :
    ∃ n ∈ s, d*mesh A i*‖chosen B z i n‖^2 ≤ measured B z i n := by
  by_contra! no
  have p : 0 < d*mesh A i := mul_pos hd (B.spacing_pos (cell i))
  let t := Real.sqrt (d*mesh A i)
  have ht : 0 < t := Real.sqrt_pos.mpr p
  have e : t^2 = d*mesh A i := Real.sq_sqrt p.le
  have lt (n) (h : n ∈ s) : ‖step B i (chosen B z i n)‖ < t*‖chosen B z i n‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,e];exact no n h
  have nz : ∃ j ∈ s, 0 < ‖a j‖ := by
    by_contra! zero
    have null : budget B z i s a ≤ 0 :=
      Finset.sum_nonpos fun j h => mul_nonpos_of_nonpos_of_nonneg (zero j h) (norm_nonneg _)
    exact live.not_ge null
  obtain ⟨j,mem,hj⟩ := nz
  have le : ‖step B i (mix B z i s a)‖ < t*budget B z i s a := by
    rw [mix,map_sum,budget,Finset.mul_sum]
    apply lt_of_le_of_lt (norm_sum_le _ _)
    apply Finset.sum_lt_sum
    · intro n hn
      rw [map_smul,norm_smul,mul_left_comm t]
      exact mul_le_mul_of_nonneg_left (lt n hn).le (norm_nonneg _)
    · refine ⟨j,mem,?_⟩
      rw [map_smul,norm_smul,mul_left_comm t]
      exact mul_lt_mul_of_pos_left (lt j mem) hj
  have sq := (sq_lt_sq₀ (norm_nonneg _) (mul_pos ht live).le).mpr le
  rw [mul_pow,e] at sq
  exact sq.not_ge test

theorem priced_seen {d : ℝ} (hd : 0 < d) (test : Priced B z d) :
    Seen B z (d/2) := by
  intro N
  apply (test N).mono
  rintro i ⟨s,a,late,p,t⟩
  obtain ⟨n,mem,h⟩ := one_loud B z i s a hd p t
  exact ⟨n,late _ mem,promote B z i n h⟩

include unit inv total nz matchAt in
theorem priced_rate {d : ℝ} (hd : 0 < d) (test : Priced B z d) :
    ∀ N, d/2 ≤ rate F N :=
  (exact_remaining D sa nn x Ω unit inv total nz (half_pos hd)).mp
    (cofinal_suffices B D sa nn x Ω unit inv total nz z matchAt (half_pos hd)
      (priced_seen B z hd test))

#print axioms promote
#print axioms one_loud
#print axioms priced_seen
#print axioms priced_rate
end StandingRoom
