import OneEdge
import SpatialTest
/-!
Only four spatial squares contain a specified edge. The one-link
exponent drops from 9 β b² to 3 β b². The move does not depend on
the sampled configuration.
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

open LongClock LastSignal YM.Mosco
open Real (exp exp_pos)
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable (z : ℕ → ∀ i, series i)

def radius (β : ℝ) := (Real.sqrt (3*β))⁻¹

theorem radius_exact {β : ℝ} (hb : 0 < β) :
    0 < radius β ∧ 3*β*(radius β)^2 = 1 := by
  unfold radius
  refine ⟨by positivity,?_⟩
  rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]

def liftEdge {i : ℕ × ℕ} (e : Edge i) (g : SU 2) : Config i :=
  Function.update (1 : Config i) e g

theorem one_edge_bound (i : ℕ × ℕ) (n : ℕ) (e : Edge i) (g : SU 2) {t : ℝ}
    (ht : 0 ≤ t) (small : Size π₂ g t) :
    changeAt B z i n (liftEdge e g)^2 ≤ (1+exp (3*beta u i*t^2))^2 * measured B z i n := by
  have ok : Allows π₂ (liftEdge e g) (single e t) := by
    intro f
    by_cases h : f = e
    · subst f
      simp only [single,liftEdge,ite_true,Function.update_self]
      exact ⟨ht,small⟩
    · simp [single,liftEdge,h,Size]
  have eq : beta u i * (energy (single e t) + faces (single e t)/2) =
      3*beta u i*t^2 := by
    rw [single_energy,single_faces (side_ge (cell i))]
    ring
  obtain ⟨a,b⟩ := one_slice_at μ₂ π₂ hπ₂ (B.coupling_pos (cell i)) (B.d (cell i)) _
    (B.step (cell i)) _ _ (profile_eq B z i n) ok eq.le
  rw [measured,jump_identity]
  exact a.trans ((mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring))

theorem natural (i : ℕ × ℕ) (n : ℕ) (e : Edge i) (g : SU 2)
    (ok : Size π₂ g (radius (beta u i))) :
    changeAt B z i n (liftEdge e g)^2 ≤ (1+exp 1)^2 * measured B z i n := by
  have k := radius_exact (B.coupling_pos (cell i))
  have h := one_edge_bound B z i n e g k.1.le ok
  rw [show 3*beta u i*(radius (beta u i))^2 = 1 from k.2] at h
  exact h

theorem live_lower (i : ℕ × ℕ) (n : ℕ)
    (orth : champion B z i n i ∈ (ℂ ∙ (B.ω (cell i)))ᗮ)
    (nz : champion B z i n i ≠ 0) :
    ∃ (e : Edge i) (g : SU 2), Size π₂ g (radius (beta u i)) ∧
      0 < changeAt B z i n (liftEdge e g)^2 ∧
      changeAt B z i n (liftEdge e g)^2 ≤ (1+exp 1)^2 * measured B z i n := by
  obtain ⟨e,g,small,pos,_⟩ := one_positive_turn B z i n orth nz
    (radius_exact (B.coupling_pos (cell i))).1
  exact ⟨e,g,small,sq_pos_of_pos pos,natural B z i n e g small⟩

#print axioms radius_exact
#print axioms one_edge_bound
#print axioms natural
#print axioms live_lower
end BothTurns
