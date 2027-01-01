import Twice
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace Difference
open BothTurns LongClock LastSignal StandingRoom YM.Mosco
attribute [local instance] LongClock.full
set_option maxHeartbeats 4000000
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable (z : ℕ → ∀ i, series i)

def twin (i : ℕ × ℕ) (n : ℕ) :=
  let y := chosen B z i n
  meanBill (atSite (B.d (cell i)) 0 y) (atSite (B.d (cell i)) 1 y)

theorem compare (i : ℕ × ℕ) (n : ℕ) :
    measured B z i n / 2 ≤ twin B z i n ∧ twin B z i n ≤ measured B z i n := by
  let _ : IsProbabilityMeasure (pathLaw (B.d (cell i))) := by
    let _ := groundLaw_probability (law i) (wave B i) (B.d (cell i)).unit
    let _ := (row_facts _ _ _ _ _ _ (B.d (cell i))).2.1
    unfold pathLaw
    infer_instance
  exact integral_cut (atSite (B.d (cell i)) 0 (chosen B z i n))
    (atSite (B.d (cell i)) 1 (chosen B z i n))

def CommonLead :=
  ∃ t : ℝ, 0 < t ∧ ∀ n, ∀ᶠ i in resolution,
    0 < t*mesh A i*‖chosen B z i n‖^2 ∧ t*mesh A i*‖chosen B z i n‖^2 ≤ twin B z i n

theorem same_question : CommonLead B z ↔ StandingRoom.Common B z := by
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t,ht,fun n => ?_⟩
    filter_upwards [h n] with i a
    exact ⟨a.1, a.2.trans (compare B z i n).2⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨t/2,half_pos ht,fun n => ?_⟩
    filter_upwards [h n] with i a
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact ⟨half_pos a.1,(div_le_div_of_nonneg_right a.2 (by norm_num)).trans (compare B z i n).1⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
    (x : ℕ → H) (Ω : H) (unit : ‖Ω‖ = 1) (inv : Ω ∈ D.ker)
    (total : closure (↑(Submodule.span ℂ (Set.range x)) : Set H) = ↑(ℂ ∙ Ω)ᗮ)
    (nz : ∀ i, x i ≠ 0)
    (matchAt : ∀ j, ∃ b, Tendsto (see B (z j) 1) resolution (𝓝 b) ∧
      ∀ n, Tendsto (see B (z j) (2*(n+1))) resolution (𝓝 (raw D sa nn (x j) n)))

include unit inv total nz matchAt in
theorem uniform_iff_lead :
    StandingRoom.Uniform D sa nn x ↔ CommonLead B z :=
  (StandingRoom.common_iff B D sa nn x Ω unit inv total nz z matchAt).symm.trans
    (same_question B z).symm

include unit inv total nz matchAt in
theorem lead_iff_gap :
    CommonLead B z ↔ ∃ m : ℝ, 0 < m ∧
      ContinuumSpectralConclusion D sa (heatFlow D sa nn) Ω m :=
  (uniform_iff_lead B z D sa nn x Ω unit inv total nz matchAt).symm.trans
    (StandingRoom.uniform_iff D sa nn x Ω unit inv total nz)

#print axioms compare
#print axioms same_question
#print axioms uniform_iff_lead
#print axioms lead_iff_gap
end Difference
