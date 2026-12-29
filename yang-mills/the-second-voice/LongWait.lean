import Separated
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace SecondVoice
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open StandingRoom BothTurns LastSignal LongClock YM.Mosco
open Real (exp exp_pos log)
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

variable (z : ℕ → ∀ i, series i)

theorem block_err (i : ℕ × ℕ) {R e : ℝ} (hr : 0 < R) (cap : R ≤ 1)
    {y : series i} (h : ‖wait B i 2 y - (R:ℂ) • y‖ ≤ e*‖y‖) (b : ℕ) :
    ‖wait B i (2*b) y - ((R^b:ℝ):ℂ) • y‖ ≤ b*e*‖y‖ := by
  induction b with
  | zero => simp [wait]
  | succ b ih =>
    let P := wait B i 2
    have id : wait B i (2*(b+1)) y - ((R^(b+1):ℝ):ℂ) • y =
        P (wait B i (2*b) y - ((R^b:ℝ):ℂ) • y) +
        ((R^b:ℝ):ℂ) • (P y - (R:ℂ) • y) := by
      unfold P
      rw [map_sub,map_smul,compose,smul_sub,smul_smul,← Complex.ofReal_mul,← pow_succ,
        show 2*(b+1)=2+(2*b) by omega]
      abel
    rw [id,Nat.cast_succ]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos hr _)]
    have u := (firm B i 2).con (wait B i (2*b) y - ((R^b:ℝ):ℂ) • y)
    have s := mul_le_of_le_one_left (norm_nonneg (P y - (R:ℂ) • y)) (pow_le_one₀ hr.le cap (n:=b))
    apply (add_le_add (u.trans ih) (s.trans h)).trans_eq
    ring

theorem separate (i : ℕ × ℕ) (b : ℕ) {R e : ℝ} (hr : 0 < R) (cap : R ≤ 1)
    {u v : series i} (low : ‖wait B i (2*b) u‖ ≤ R^b/4*‖u‖)
    (fine : (b:ℝ)*e ≤ R^b/4)
    (h : ‖wait B i 2 v - (R:ℂ) • v‖ ≤ e*‖v‖) :
    ‖inner ℂ u v‖ ≤ 1/2*‖u‖*‖v‖ := by
  let w := wait B i (2*b) v - ((R^b:ℝ):ℂ) • v
  have err : ‖w‖ ≤ R^b/4*‖v‖ :=
    (block_err B i hr cap h b).trans (mul_le_mul_of_nonneg_right fine (norm_nonneg _))
  have id : ((R^b:ℝ):ℂ) * inner ℂ u v =
      inner ℂ (wait B i (2*b) u) v - inner ℂ u w := by
    unfold w
    rw [symmetric,inner_sub_right,inner_smul_right,sub_sub_cancel]
  apply le_of_mul_le_mul_left _ (pow_pos hr b)
  have nu : ‖((R^b:ℝ):ℂ)‖ = R^b := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos hr _)]
  conv_lhs => lhs; rw [← nu]
  rw [← norm_mul,id]
  refine (norm_sub_le _ _).trans ?_
  apply (add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right low (norm_nonneg _))) ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left err (norm_nonneg _)))).trans_eq
  ring

#print axioms block_err
#print axioms separate
end SecondVoice
