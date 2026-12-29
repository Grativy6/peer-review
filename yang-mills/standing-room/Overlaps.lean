import MoreTime
/-! A test vector can be chosen after seeing the winner. The decay
check must still apply to the vector actually used. -/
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

theorem movement (i : ℕ × ℕ) (n b : ℕ) {p e : ℝ} (hp : 0 < p)
    (he : 0 < e) (high : 1-e^2 < p^b) (lag : slow B z i n p) :
    ‖chosen B z i n - wait B i b (chosen B z i n)‖ < e*‖chosen B z i n‖ := by
  obtain ⟨live,late⟩ := future B z i n hp lag b
  have h := firm B i b (chosen B z i n)
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  linarith only [h,late,mul_lt_mul_of_pos_right high live]

theorem split_estimate (i : ℕ × ℕ) (b : ℕ) (v w : series i) :
    ‖inner ℂ v w‖ ≤ ‖v - wait B i b v‖*‖w‖ + ‖v‖*‖wait B i b w‖ := by
  have id : inner ℂ v w = inner ℂ (v-wait B i b v) w + inner ℂ v (wait B i b w) := by
    rw [inner_sub_left,symmetric,sub_add_cancel]
  rw [id]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

/-- Reference vectors may vary from round to round and with the lattice. -/
def Contact (i : ℕ × ℕ) (n b : ℕ) (e : ℝ) :=
  0 < ‖chosen B z i n‖ ∧ ∃ w : series i, 0 < ‖w‖ ∧
    ‖chosen B z i n‖ * (‖wait B i b w‖ + e*‖w‖) ≤
      ‖inner ℂ (chosen B z i n) w‖

theorem apart (i : ℕ × ℕ) (n b : ℕ) {p e : ℝ} (hp : 0 < p)
    (he : 0 < e) (high : 1-e^2 < p^b) (lag : slow B z i n p) :
    ¬ Contact B z i n b e := by
  rintro ⟨_,w,nw,c⟩
  have u := movement B z i n b hp he high lag
  have t := c.trans (split_estimate B i b (chosen B z i n) w)
  linarith only [t,mul_lt_mul_of_pos_right u nw]

/-- Allow arbitrary realignment as long as the reoriented old
signal has at most the old norm and at most its cooled norm. -/
def Near (B : Family u A) (z : ℕ → ∀ i, series i) (i : ℕ × ℕ) (old n : ℕ) (c : ℝ) :=
  ∃ w : series i, ‖w‖ ≤ ‖chosen B z i old‖ ∧
    (∀ b, ‖wait B i b w‖ ≤ ‖wait B i b (chosen B z i old)‖) ∧
    c*‖chosen B z i n‖*‖chosen B z i old‖ ≤ ‖inner ℂ (chosen B z i n) w‖

theorem same_pose {i : ℕ × ℕ} {old n : ℕ} {c : ℝ}
    (ov : c*‖chosen B z i n‖*‖chosen B z i old‖ ≤
      ‖inner ℂ (chosen B z i n) (chosen B z i old)‖) : Near B z i old n c :=
  ⟨chosen B z i old,le_rfl,fun _ => le_rfl,ov⟩

theorem realign {i : ℕ × ℕ} {old n : ℕ} {c : ℝ}
    (U : series i →L[ℂ] series i) (small : ∀ y, ‖U y‖ ≤ ‖y‖)
    (comm : ∀ y, LongClock.trans B i (U y) = U (LongClock.trans B i y))
    (ov : c*‖chosen B z i n‖*‖chosen B z i old‖ ≤
      ‖inner ℂ (chosen B z i n) (U (chosen B z i old))‖) : Near B z i old n c := by
  refine ⟨_,small _,?_,ov⟩
  have p (k : ℕ) (v : series i) :
      ((LongClock.trans B i)^k) (U v) = U (((LongClock.trans B i)^k) v) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,comm]
  intro b
  unfold wait
  rw [p]
  exact small _

theorem convert_near {i : ℕ × ℕ} {old n b : ℕ} {c e : ℝ} (he : 0 < e)
    (gap : ‖wait B i b (chosen B z i old)‖ < (c-e) * ‖chosen B z i old‖)
    (live : 0 < ‖chosen B z i n‖) (near : Near B z i old n c) :
    Contact B z i n b e := by
  obtain ⟨w,l,k,t⟩ := near
  have h : ‖wait B i b w‖ + e*‖w‖ < c * ‖chosen B z i old‖ := by
    linarith only [k b,gap,mul_le_mul_of_nonneg_left l he.le]
  have v : ‖chosen B z i n‖ * (‖wait B i b w‖ + e*‖w‖) < ‖inner ℂ (chosen B z i n) w‖ :=
    (mul_lt_mul_of_pos_left h live).trans_le (by linarith only [t])
  have nz : w ≠ 0 := by intro u; simp [u] at v
  exact ⟨live,w,norm_pos_iff.mpr nz,v.le⟩

#print axioms movement
#print axioms split_estimate
#print axioms apart
#print axioms same_pose
#print axioms realign
#print axioms convert_near
end StandingRoom
