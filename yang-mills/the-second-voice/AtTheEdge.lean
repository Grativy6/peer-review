import PreviousBlock
/-! A fixed late winner is nearly an edge vector after discarding
a lattice-dependent initial segment. No common convergence speed is assumed. -/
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



def Resembles (i : ℕ × ℕ) (n : ℕ) (R e : ℝ) :=
  0 < ‖old B z i n‖ ∧
    ‖wait B i 2 (old B z i n) - (R:ℂ) • old B z i n‖ < e*‖old B z i n‖

theorem residual (i : ℕ × ℕ) (y : series i) (R : ℝ) :
    ‖wait B i 2 y - (R:ℂ) • y‖^2 =
      ‖wait B i 2 y‖^2 - 2*R*‖wait B i 1 y‖^2 + R^2*‖y‖^2 := by
  rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  change ‖wait B i 2 y‖^2-2*((R:ℂ)*inner ℂ (wait B i 2 y) y).re + _ = _
  rw [Complex.re_ofReal_mul,twice_wait]
  ring

include nz matchAt in
theorem old_upper (n : ℕ) {r : ℝ} (hr : edge F ^ 2 < r) :
    ∀ᶠ i in resolution, ‖wait B i 2 (old B z i n)‖^2 < r*‖old B z i n‖^2 := by
  have pos := live_score D sa nn x nz
  have h := fun j => shape D sa nn (x j)
  have p : 0 < edge F := (div_pos (pos 0 1) (pos 0 0)).trans_le (below h 0 0)
  have caps := (edge_iff h p.le).mp le_rfl
  have u (j) : ∀ᶠ i in resolution, board B z i j (n+2) < r*board B z i j n := by
    have le := (caps j (n+1)).trans (mul_le_mul_of_nonneg_left (caps j n) p.le)
    rw [← mul_assoc,← sq] at le
    exact (board_limit B D sa nn x z matchAt j (n+2)).eventually_lt
      ((board_limit B D sa nn x z matchAt j n).const_mul r)
      (le.trans_lt (mul_lt_mul_of_pos_right hr (pos j n)))
  have near : ∀ᶠ i in resolution, ∀ j ≤ n, board B z i j (n+2) < r*board B z i j n :=
    (eventually_all_finite (Set.finite_Iic n)).mpr fun j _ => u j
  filter_upwards [near] with i ok
  have t := ok _ (enters B z i n)
  have d : 0 < 1+arrival B (champion B z i n) 0 i :=
    add_pos_of_pos_of_nonneg zero_lt_one (board_pos _ _ _ _ _)
  rw [board,board,← mul_div_assoc,div_lt_div_iff_of_pos_right d] at t
  rw [previous_norm,base]
  exact t

theorem old_lower (i : ℕ × ℕ) (n : ℕ) {p : ℝ} (lag : slow B z i n p) :
    0 < ‖old B z i n‖ ∧ p*‖old B z i n‖^2 < ‖wait B i 1 (old B z i n)‖^2 := by
  have d : 0 < 1+arrival B (champion B z i n) 0 i :=
    add_pos_of_pos_of_nonneg zero_lt_one (board_pos _ _ _ _ _)
  have l := lt_of_not_ge lag
  change p*board B z i (winner B z i n) n+0 < board B z i (winner B z i n) (n+1) at l
  rw [add_zero,board,board,← mul_div_assoc,div_lt_div_iff_of_pos_right d] at l
  have u : p*‖old B z i n‖^2 < ‖wait B i 1 (old B z i n)‖^2 := by
    rw [base,previous_norm];exact l
  refine ⟨norm_pos_iff.mpr (fun eq => ?_),u⟩
  simp [eq] at u

include nz matchAt in
theorem late_edge {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ i in resolution, Resembles B z i n (edge F) e := by
  have pos := live_score D sa nn x nz
  have h := fun j => shape D sa nn (x j)
  let R := edge F
  have p : 0 < R := (div_pos (pos 0 1) (pos 0 0)).trans_le (below h 0 0)
  let d := min (R/2) (e^2/(8*R))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hp : 0 < R-d := sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self p))
  have diff : d*(8*R) ≤ e^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have fail : ¬ ∀ j, Caps (F j) (R-d) :=
    mt (edge_iff h hp.le).mpr (sub_lt_self R hd).not_ge
  have ve := vanishing_error hp
  obtain ⟨N,late⟩ := uniform_failure h (board_shape B z)
    (board_limit B D sa nn x z matchAt) LastSignal.returns
    (fun i => exact_screen _ (board_shape B z i)) hp ve ve fail
  filter_upwards [eventually_ge_atTop N] with n hn
  have m : edge F ^2 < R^2+e^2/2 := lt_add_of_pos_right _ (by positivity)
  filter_upwards [late,old_upper B D sa nn x nz z matchAt n m] with i lag high
  obtain ⟨live,lo⟩ := old_lower B z i n (lag n hn)
  refine ⟨live,?_⟩
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [residual,mul_pow]
  change ‖wait B i 2 (old B z i n)‖^2 - 2*R*‖wait B i 1 (old B z i n)‖^2 +
    R^2*‖old B z i n‖^2 < _
  linarith only [high,mul_lt_mul_of_pos_left lo p,
    mul_le_mul_of_nonneg_right diff (sq_nonneg ‖old B z i n‖),
    mul_nonneg (sq_nonneg e) (sq_nonneg ‖old B z i n‖)]

#print axioms residual
#print axioms old_upper
#print axioms old_lower
#print axioms late_edge
end SecondVoice
