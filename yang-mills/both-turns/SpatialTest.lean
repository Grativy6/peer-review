import FiniteWindow
/-!
Only spatial differences of the selected profile enter this sufficient
condition. No bound on the ambient spectral gap is supplied to the test.
-/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace BothTurns
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open LastSignal LongClock YM.Mosco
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


def Responds (L d : ℝ) (i : ℕ × ℕ) (n : ℕ) :=
  ∃ (h : Config i) (b : Edge i → ℝ), Allows π₂ h b ∧ beta u i * energy b ≤ L ∧
    d * mesh A i * ‖chosen B z i n‖^2 ≤ changeAt B z i n h ^ 2

def payRate (L d : ℝ) := d / (2*(1+exp (9*L))^2)

theorem paid {L d : ℝ} (i : ℕ × ℕ) (n : ℕ) (yes : Responds B z L d i n) :
    Here B z i n (payRate L d) := by
  obtain ⟨h,b,ok,cost,move⟩ := yes
  have jump := move.trans (lower B z i n ok cost)
  let m := payRate L d
  change 2*(1-exp (-m*mesh A i))*‖chosen B z i n‖^2 ≤ measured B z i n
  have e : 2*m*(1+exp (9*L))^2=d := by unfold m payRate;field_simp
  have a : 2*m*mesh A i*‖chosen B z i n‖^2 ≤ measured B z i n := by
    apply le_of_mul_le_mul_left _ (show 0 < (1+exp (9*L))^2 by positivity)
    rw [← e] at jump
    linarith only [jump]
  apply le_trans _ a
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (-m*mesh A i)])
    (sq_nonneg _)

theorem pay_pos (L : ℝ) {d : ℝ} (hd : 0 < d) : 0 < payRate L d := by
  unfold payRate
  positivity

include unit inv total nz matchAt
theorem whole_from_spatial {L d : ℝ} (hd : 0 < d)
    (response : Cofinal resolution (Responds B z L d)) :
    ContinuumSpectralConclusion D sa S Ω (payRate L d) := by
  apply cofinal_suffices B D sa nn x Ω unit inv total nz z matchAt (pay_pos _ hd)
  intro N
  apply (response N).mono
  rintro i ⟨n,hn,hit⟩
  exact ⟨n,hn,paid B z i n hit⟩

theorem collapse
    (none : ¬ ∃ m : ℝ, 0 < m ∧ ContinuumSpectralConclusion D sa S Ω m)
    (L : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ N, ∀ᶠ i in resolution, ∀ n ≥ N, ∀ (h : Config i) (b : Edge i → ℝ),
      Allows π₂ h b → beta u i * energy b ≤ L →
      changeAt B z i n h ^2 < d * mesh A i * ‖chosen B z i n‖^2 := by
  have hp := pay_pos L hd
  obtain ⟨N,fail⟩ := obstruction B D sa nn x Ω unit inv total nz z matchAt hp
    (fun g => none ⟨_,hp,g⟩)
  refine ⟨N,?_⟩
  filter_upwards [fail] with i bad
  intro n hn h b ok cost
  exact lt_of_not_ge fun le => bad n hn (paid B z i n ⟨h,b,ok,cost,le⟩)

#print axioms paid
#print axioms pay_pos
#print axioms whole_from_spatial
#print axioms collapse
end BothTurns
