import AnyRound
/-! The stronger order, letting the contest run forever on each
individual lattice, is sensitive to any nonzero vacuum component. -/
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

abbrev vac (i : ℕ × ℕ) := B.ω (cell i)

theorem stationary (i : ℕ × ℕ) : LongClock.trans B i (vac B i) = vac B i := by
  unfold LongClock.trans vac
  obtain ⟨red,eq⟩ := B.step (cell i)
  rw [eq]
  apply Subtype.ext
  change normalizedSlab _ (B.ω (cell i)).val = (B.ω (cell i)).val
  rw [B.vac]
  exact (B.d (cell i)).vac

theorem stay (i : ℕ × ℕ) (n : ℕ) : ((LongClock.trans B i)^n) (vac B i) = vac B i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,stationary]

theorem persistent (i : ℕ × ℕ) (n : ℕ) (y : series i) :
    inner ℂ (vac B i) (((LongClock.trans B i)^n) y) = inner ℂ (vac B i) y := by
  have h := (ProbeBridge.symm_norm _ _ _ (B.spacing_pos (cell i)) (B.physical (cell i))).1
  rw [← ShortTime.symmetric_power _ h,stay]

theorem offset (i : ℕ × ℕ) (n j : ℕ) :
    ‖inner ℂ (vac B i) (z j i)‖^2 ≤ arrival B (z j) n i := by
  have h := (ProbeBridge.symm_norm _ _ _ (B.spacing_pos (cell i)) (B.physical (cell i))).1
  rw [arrival,LastSignal.index,mul_assoc,TurnBack.twice _ _ h]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← persistent B i ((n+1)*k (mesh A i)) (z j i)]
  have t := norm_inner_le_norm (𝕜:=ℂ) (vac B i)
    (((LongClock.trans B i)^((n+1)*k (mesh A i))) (z j i))
  rwa [show ‖vac B i‖ = 1 from B.un _,one_mul] at t

theorem no_floor {f : ℕ → ℝ} (h : Shape f) {d p : ℝ}
    (pos : 0 < d) (lo : ∀ n, d ≤ f n) (hp : 0 < p) (lt : p < 1) : ¬ Caps f p := by
  intro cap
  obtain ⟨n,small⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le lt).eventually
    (gt_mem_nhds pos)).exists
  exact small.not_ge ((lo n).trans (back h hp n (cap n)))

theorem speck (i : ℕ × ℕ) (j : ℕ) (nonzero : inner ℂ (vac B i) (z j i) ≠ 0)
    {m : ℝ} (hm : 0 < m) : ∀ᶠ n in atTop, ¬ Here B z i n m := by
  have lt : q m < 1 := by rw [← show q 0 = 1 by simp [q]];exact strict_q hm
  have base : 0 < 1+arrival B (z j) 0 i :=
    add_pos_of_pos_of_nonneg zero_lt_one (board_pos _ _ _ _ _)
  have bad : ¬ ∀ a, Caps (board B z i a) (q m) := by
    intro cap
    exact no_floor (board_shape B z i j)
      (div_pos (sq_pos_of_pos (norm_pos_iff.mpr nonzero)) base)
      (fun n => div_le_div_of_nonneg_right (offset B z i n j) base.le)
      (q_pos m) lt (cap j)
  have e := vanishing_error (q_pos m)
  have fail := eventually_fails (board_shape B z i) (exact_screen _ (board_shape B z i))
    (q_pos m) e bad e
  exact fail.mono fun n no yes => no (hit_pass B z hm i n yes)

#print axioms stationary
#print axioms stay
#print axioms persistent
#print axioms offset
#print axioms no_floor
#print axioms speck
end StandingRoom
