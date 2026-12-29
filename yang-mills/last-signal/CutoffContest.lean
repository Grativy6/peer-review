import MovingTarget
import WilsonFamily
/-!
Compute every comparison from this lattice alone. Fair scheduling
does not require the same tie decisions across different lattices.
-/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace LastSignal
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open LongClock Real YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

variable (z : ℕ → ∀ i, series i)
def board (i : ℕ × ℕ) (j n : ℕ) :=
  arrival B (z j) n i / (1+arrival B (z j) 0 i)
def winner (i : ℕ × ℕ) := choose circuit (board B z i) 1

theorem board_pos (i : ℕ × ℕ) (j n : ℕ) : 0 ≤ arrival B (z j) n i :=
  (LongClock.returns _ _ (B.spacing_pos (cell i)) (B.law (cell i))).pos _

theorem board_shape (i : ℕ × ℕ) (j : ℕ) : Shape (board B z i j) := by
  let T := trans B i
  let r := k (mesh A i)
  have p : 0 < 1+arrival B (z j) 0 i :=
    add_pos_of_pos_of_nonneg zero_lt_one (board_pos _ _ _ _ _)
  have sym := (ProbeBridge.symm_norm _ _ _
    (B.spacing_pos (cell i)) (B.physical (cell i))).1
  have e (n : ℕ) : arrival B (z j) n i = returnAt ((T^r)^2) (z j i) (n+1) := by
    unfold arrival returnAt
    rw [← pow_mul,← pow_mul,show r*(2*(n+1)) = index (mesh A i) n from Nat.mul_comm _ _]
  refine ⟨?_,fun n => div_nonneg (board_pos _ _ _ _ _) p.le,?_,?_⟩
  · unfold board
    exact (div_le_one p).mpr (by linarith)
  · apply antitone_nat_of_succ_le
    intro n
    apply div_le_div_of_nonneg_right _ p.le
    apply (LongClock.returns T (z j i) (B.spacing_pos (cell i)) (B.law (cell i))).mono
    rw [jumps];omega
  · intro n
    unfold board
    rw [div_pow,div_mul_div_comm,← sq (1+arrival B (z j) 0 i)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [e,e,e]
    exact TurnBack.convex _ _ (T^r) (ShortTime.symmetric_power T sym r) rfl (n+1)

theorem hit_pass {m : ℝ} (hm : 0 < m) (i : ℕ × ℕ) (n : ℕ)
    (yes : Detect B (z (winner B z i n)) n m i) :
    Pass (board B z i) (winner B z i) (q m) (fun _ => 0) n := by
  rw [Pass,add_zero,board,board,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((at_cutoff B _ n _ hm i).1 yes)
    (add_nonneg zero_le_one (board_pos _ _ _ _ _))

theorem candidates {p : ℕ → (ℕ × ℕ) → Prop} (each : ∀ j, ∀ᶠ i in resolution, p j i)
    (n : ℕ) : ∀ᶠ i in resolution, p (winner B z i n) i := by
  induction n with
  | zero => exact each 0
  | succ n ih =>
    filter_upwards [ih,each (circuit n)] with i old new
    rcases two_options circuit (board B z i) 1 n with h|h
    · unfold winner; rw [h]; exact new
    · unfold winner; rw [h]; exact old

#print axioms board_pos
#print axioms board_shape
#print axioms hit_pass
#print axioms candidates
end LastSignal

