import SlowSpan
/-! Form a linear combination only after selecting the winners at this
site. The same list of rounds must work on every sufficiently late site. -/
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

open BothTurns LongClock LastSignal YM.Mosco
open Real (exp exp_pos)
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable (z : ℕ → ∀ i, series i)

def voices (i : ℕ × ℕ) (s : Finset ℕ) (j : s) := chosen B z i j.val
def combinations (i : ℕ × ℕ) (s : Finset ℕ) :=
  Submodule.span ℂ (Set.range (voices B z i s))

def Quiet (i : ℕ × ℕ) (b : ℕ) (e : ℝ) (s : Finset ℕ) :=
  LinearIndependent ℂ (voices B z i s) ∧
    ∀ v ∈ combinations B z i s, ‖v - wait B i b v‖ ≤ e*‖v‖

theorem pair_bound {i : ℕ × ℕ} {c e : ℝ} {b : ℕ} {s : Finset ℕ}
    (all : Crowd B z i b e c s) (j k : s) (ne : j ≠ k) :
    ‖inner ℂ (voices B z i s j) (voices B z i s k)‖ ≤
      c * ‖voices B z i s j‖ * ‖voices B z i s k‖ := by
  have nj : j.val ≠ k.val := fun h => ne (Subtype.ext h)
  unfold voices
  rcases lt_or_gt_of_ne nj with h|h
  · have u := mt (same_pose B z) (all.2 j.val j.property k.val k.property h)
    rw [← inner_conj_symm,RCLike.norm_conj,mul_right_comm c]
    exact (lt_of_not_ge u).le
  · exact (lt_of_not_ge (mt (same_pose B z) (all.2 k.val k.property j.val j.property h))).le

theorem combine {i : ℕ × ℕ} {b : ℕ} {s : Finset ℕ} {c e : ℝ}
    (hc : 0 < c) (he : 0 < e) (size : s.card*c ≤ (1:ℝ)/2)
    (all : Crowd B z i b (e*c) c s) :
    Quiet B z i b e s := by
  have dim : (Fintype.card s : ℝ)*c ≤ 1/2 := by rw [Fintype.card_coe];exact size
  have l (j : s) : 0 < ‖voices B z i s j‖ := (all.1 j.val j.property).1
  have sep := pair_bound B z all
  exact ⟨free _ hc dim l sep,
    whole_span _ hc dim l sep _ he (fun j => (all.1 j.val j.property).2)⟩

theorem missed {i : ℕ × ℕ} {b r : ℕ} {s : Finset ℕ} {e : ℝ}
    (size : r < s.card) (all : Quiet B z i b e s)
    (measure : series i →ₗ[ℂ] (Fin r → ℂ)) :
    ∃ v ∈ combinations B z i s, v ≠ 0 ∧ measure v = 0 ∧ ‖v-wait B i b v‖ ≤ e*‖v‖ := by
  have dep : ¬ LinearIndependent ℂ (fun j : s => measure (voices B z i s j)) := by
    intro li
    have h := li.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at h
    exact size.not_ge h
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨a,zero,j,ne⟩ := dep
  let v := ∑ j : s, a j • voices B z i s j
  have mem : v ∈ combinations B z i s :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨a,rfl⟩
  refine ⟨v,mem,fun h => ne (Fintype.linearIndependent_iff.mp all.1 a h j),?_,all.2 _ mem⟩
  unfold v
  rw [map_sum]
  simp_rw [map_smul]
  exact zero

#print axioms pair_bound
#print axioms combine
#print axioms missed
end StandingRoom
