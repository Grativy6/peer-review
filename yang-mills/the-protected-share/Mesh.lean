import ShortArc
/-! The cost of a permitted turn can be made subexponential in depth.
Here v, the volume index, is unrestricted. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
open SiteFloor
open AfterStep Separate
open Listening
namespace Guard
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i

open Real (exp log)
theorem inexpensive {b₀ : ℝ} (Apos : 0 < A) (running : PhysicalRunning 2 A b₀ u)
    {r : ℝ} (hr : 1/2 < r) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ l : ℕ in atTop, ∀ V : ℕ,
      mesh A (l,V) * factor u (l,V) k ≤ r^l := by
  let h := log (2*r) / 2
  let B₀ := |8*b₀*log 2| + 1
  have rh : 0 < r := by linarith
  have hp : 0 < h := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have pb : 0 < B₀ := by unfold B₀;positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (24*B₀/h)
  have pk : 0 < (k:ℝ) := lt_trans (by positivity) hk
  obtain ⟨N,hN⟩ := exists_nat_gt ((log A + (k:ℝ) - 1)/h)
  have lim := leading Apos running
  have up : 8*b₀*log 2 < B₀ :=
    (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨k,by exact_mod_cast pk,?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds up),eventually_ge_atTop N,eventually_gt_atTop 0]
    with l small lg lp
  intro V
  have pl : 0 < (l:ℝ) := by exact_mod_cast lp
  have bound : beta u (l,V) / (l:ℝ) < B₀ := small
  have bet := (div_lt_iff₀ pl).mp bound
  have low : log A + (k:ℝ) - 1 ≤ (l:ℝ)*h :=
    ((div_lt_iff₀ hp).mp hN).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lg) hp.le)
  have part : 24*beta u (l,V) / k ≤ (l:ℝ)*h := by
    rw [div_le_iff₀ pk]
    linarith only [bet,mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hk) pl]
  have all : log A + (24*beta u (l,V)/k + k - 1) ≤ (l:ℝ)*log (2*r) := by
    unfold h at low part
    linarith only [low,part]
  have t := Real.exp_le_exp.mpr all
  rw [Real.exp_add,Real.exp_log Apos,Real.exp_nat_mul,Real.exp_log (by positivity : 0 < 2*r),
      mul_pow] at t
  change A / (2:ℝ)^l * _ ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (r^l)]
  exact t

#print axioms inexpensive
end Guard
