import WilsonReply
import PriceOfMotion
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
abbrev Edge (i : ℕ × ℕ) := TorusEdges (YM.Variational135.side (cell i))
abbrev Config (i : ℕ × ℕ) := Edge i → SU 2
abbrev law (i : ℕ × ℕ) := productHaar (Edge i) μ₂
abbrev wave (i : ℕ × ℕ) := (B.d (cell i)).Ω
abbrev champion (i : ℕ × ℕ) (n : ℕ) := z (winner B z i n)
abbrev chosen (i : ℕ × ℕ) (n : ℕ) := prepared B (champion B z i n) n i
abbrev measured (i : ℕ × ℕ) (n : ℕ) := jump B (champion B z i n) n i

theorem profile_exists (i : ℕ × ℕ) (n : ℕ) :
    ∃ F : C(Config i,ℂ), (chosen B z i n).val =
      ContinuousMap.toLp 2 (law i) ℂ (wave B i * F) := by
  have h : 0 < k (mesh A i) := Nat.ceil_pos.mpr (one_div_pos.mpr (B.spacing_pos (cell i)))
  obtain ⟨l,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos (show 0 < n+2 by omega) h).ne'
  unfold chosen prepared
  rw [e,pow_succ',mul_apply_eq_comp]
  exact realize μ₂ π₂ hπ₂ (B.d (cell i)) (trans B i) (B.step (cell i)) _

def profile (i : ℕ × ℕ) (n : ℕ) := (profile_exists B z i n).choose

theorem profile_eq (i : ℕ × ℕ) (n : ℕ) : (chosen B z i n).val =
      ContinuousMap.toLp 2 (law i) ℂ (wave B i * profile B z i n) :=
  (profile_exists B z i n).choose_spec

def quote (i : ℕ × ℕ) (n : ℕ) (h : Config i) (b : Edge i → ℝ) :=
  reply (law i) (wave B i) (profile B z i n) h (price (beta u i) b)

def changeAt (i : ℕ × ℕ) (n : ℕ) (h : Config i) :=
  mean (law i) (wave B i) (profile B z i n) h

theorem winner_bound (i : ℕ × ℕ) (n : ℕ) {h : Config i} {b : Edge i → ℝ}
    (ok : Allows π₂ h b) :
    changeAt B z i n h ^2 ≤ quote B z i n h b * (1+price (beta u i) b) ∧
      quote B z i n h b ≤ (1+price (beta u i) b) * measured B z i n := by
  rw [measured,jump_identity]
  exact one_slice μ₂ π₂ hπ₂ (B.coupling_pos (cell i)) (B.d (cell i))
    _ (B.step (cell i)) _ _ (profile_eq B z i n) ok

theorem lower (i : ℕ × ℕ) (n : ℕ) {h : Config i} {b : Edge i → ℝ}
    (ok : Allows π₂ h b) {L : ℝ} (cost : beta u i * energy b ≤ L) :
    changeAt B z i n h ^ 2 ≤ (1+exp (9*L))^2 * measured B z i n := by
  obtain ⟨left,right⟩ := winner_bound B z i n ok
  have a : 0 < 1+price (beta u i) b := add_pos zero_lt_one (exp_pos _)
  have cmp : 1+price (beta u i) b ≤ 1+exp (9*L) := add_le_add_right
    (Real.exp_le_exp.mpr (by linarith only [cost])) _
  apply left.trans
  apply (mul_le_mul_of_nonneg_right right a.le).trans
  rw [mul_right_comm,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.le cmp 2) (sq_nonneg _)

def Witness (i : ℕ × ℕ) (n : ℕ) (m : ℝ) :=
  ∃ (h : Config i) (b : Edge i → ℝ), Allows π₂ h b ∧
    (1+price (beta u i) b)*(2*m*mesh A i*‖chosen B z i n‖^2) ≤ quote B z i n h b

theorem witness_pays (i : ℕ × ℕ) (n : ℕ) (m : ℝ)
    (yes : Witness B z i n m) : Here B z i n m := by
  obtain ⟨h,b,ok,s⟩ := yes
  have pos : 0 < 1+price (beta u i) b := add_pos zero_lt_one (exp_pos _)
  have e := le_of_mul_le_mul_left (s.trans (winner_bound B z i n ok).2) pos
  apply le_trans _ e
  exact mul_le_mul_of_nonneg_right
    (by linarith only [Real.add_one_le_exp (-m*mesh A i)]) (sq_nonneg _)

#print axioms profile_exists
#print axioms profile_eq
#print axioms winner_bound
#print axioms lower
#print axioms witness_pays
end BothTurns
