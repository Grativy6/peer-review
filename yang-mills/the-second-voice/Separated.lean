import AtTheEdge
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

section Geometry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H)

theorem elbow (apart : ‖inner ℂ u v‖ ≤ 1/2*‖u‖*‖v‖) :
    ‖u‖+‖v‖ ≤ 2*‖u+v‖ := by
  have cross := (abs_le.mp ((Complex.abs_re_le_norm (inner ℂ u v)).trans apart)).1
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,norm_add_sq (𝕜:=ℂ)]
  change (‖u‖+‖v‖)^2 ≤ 2^2*(‖u‖^2 + 2*(inner ℂ u v).re+‖v‖^2)
  linarith only [cross,sq_nonneg (‖u‖-‖v‖)]

theorem stable (apart : ‖inner ℂ u v‖ ≤ 1/2*‖u‖*‖v‖) (a b : ℂ) :
    ‖a‖*‖u‖+‖b‖*‖v‖ ≤ 2*‖a • u+b • v‖ := by
  rw [← norm_smul,← norm_smul]
  apply elbow
  rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj,
    norm_smul,norm_smul]
  linarith only [mul_le_mul_of_nonneg_left apart (mul_nonneg (norm_nonneg a) (norm_nonneg b))]

theorem shared (apart : ‖inner ℂ u v‖ ≤ 1/2*‖u‖*‖v‖) (a b : ℂ)
    (L : H →L[ℂ] H) {e : ℝ} (he : 0 < e)
    (left : ‖L u‖ ≤ e*‖u‖) (right : ‖L v‖ ≤ e*‖v‖) :
    ‖L (a • u+b • v)‖ ≤ 2*e*‖a • u+b • v‖ := by
  rw [map_add,map_smul,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  linarith only [mul_le_mul_of_nonneg_left left (norm_nonneg a),
    mul_le_mul_of_nonneg_left right (norm_nonneg b),
    mul_le_mul_of_nonneg_left (stable u v apart a b) he.le]

end Geometry

def err (i : ℕ × ℕ) (R : ℝ) : series i →L[ℂ] series i :=
  wait B i 2 - (R:ℂ) • (1 : series i →L[ℂ] series i)

theorem diagonal (i : ℕ × ℕ) (R e : ℝ) (v : series i)
    (small : ‖err B i R v‖ ≤ e*‖v‖) :
    (R-e)*‖v‖^2 ≤ ‖wait B i 1 v‖^2 := by
  have u := (abs_le.mp ((Complex.abs_re_le_norm (inner ℂ (err B i R v) v)).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right small (norm_nonneg v))))).1
  change -(e*‖v‖*‖v‖) ≤ (inner ℂ (wait B i 2 v - (R:ℂ) • v) v).re at u
  rw [inner_sub_left,inner_smul_left,Complex.conj_ofReal,Complex.sub_re,
    Complex.re_ofReal_mul,twice_wait] at u
  have eq : (inner ℂ v v).re = ‖v‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) v).symm
  rw [eq] at u
  linarith only [u]

theorem miss (i : ℕ × ℕ) {R e m : ℝ} (he : 0 < e) (hm : 0 < m)
    (space : q m < R-2*e) {j n : ℕ}
    (l : Resembles B z i j R e) (r : Resembles B z i n R e)
    (apart : ‖inner ℂ (old B z i j) (old B z i n)‖ ≤
      1/2*‖old B z i j‖*‖old B z i n‖) :
    ¬ can B z (2*m) i j n := by
  rintro ⟨v,mem,nz,yes⟩
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp mem
  let y := a • old B z i j + b • old B z i n
  have eq : wait B i 1 y = a • chosen B z i j + b • chosen B z i n := by
    unfold y
    rw [map_add,map_smul,map_smul,reheated,reheated]
  rw [← eq] at nz yes
  have pos : 0 < ‖y‖ := norm_pos_iff.mpr fun zero => nz (by rw [zero,map_zero])
  have low := diagonal B i R (2*e) y
    (shared _ _ apart a b (err B i R) he l.2.le r.2.le)
  have hi := cost_back B i y hm (sub_nonpos.mp yes)
  exact (mul_lt_mul_of_pos_right space (sq_pos_of_pos pos)).not_ge (low.trans hi)

#print axioms elbow
#print axioms stable
#print axioms shared
#print axioms diagonal
#print axioms miss
end SecondVoice
