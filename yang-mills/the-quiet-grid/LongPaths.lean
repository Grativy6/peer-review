import SignalBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! From an L² contraction on each intermediate factor to the path price.
In the application, u and v are the centered densities on the two end
bonds. A fixed translation can be absorbed in either factor. -/
open Real
open scoped RealInnerProductSpace
noncomputable section
namespace LongPaths
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem bridge {β : ℝ} (n k : ℕ) (u v : V) (T : ℕ → V → V)
    (hu : ‖u‖ ≤ exp (3*β)) (hv : ‖v‖ ≤ exp (3*β))
    (contract : ∀ i w, ‖T i w‖ ≤ exp (-OrbitMix.rate n)*‖w‖) :
    |⟪v,Nat.rec (motive:=fun _ => V) u (fun j w => T j w) k⟫| ≤
      Price.deviation β (k+4) n := by
  let x := Nat.rec (motive:=fun _ => V) u (fun j w => T j w)
  have b : ∀ j, ‖x j‖ ≤ exp (3*β-j*OrbitMix.rate n) := by
    intro j
    induction j with
    | zero => rw [Nat.cast_zero,zero_mul,sub_zero];exact hu
    | succ j ih =>
      change ‖T j (x j)‖ ≤ _
      apply (contract j _).trans
      apply (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans
      rw [← exp_add,Nat.cast_succ]
      exact le_of_eq (congrArg exp (by ring))
  refine (abs_real_inner_le_norm v (x k)).trans ?_
  apply (mul_le_mul hv (b k) (norm_nonneg _) (exp_pos _).le).trans
  unfold Price.deviation
  rw [← exp_add,Nat.cast_add,Nat.cast_ofNat]
  exact le_of_eq (congrArg exp (by ring))

theorem density_norm {B m : ℝ} (bound : m^2 ≤ exp (6*B)) :
    m ≤ exp (3*B) := by
  have t : (exp (3*B))^2 = exp (6*B) := by
    rw [sq,← exp_add];congr 1;ring
  nlinarith only [bound,t,exp_pos (3*B)]

/-- Numerical scale certificate. There is no enumeration of a large
lattice and the volume is a count of readouts, not a sample count. -/
theorem large_example :
    let r : ℕ := 2^19
    let β := log (r:ℝ)
    let J : ℕ := 3*r^3
    3*β*π^2 ≤ 2*(16:ℝ)^2 ∧
    √(J:ℝ)*Price.deviation β r 16 ≤ (1/(r:ℝ))/4 := by
  intro r β J
  have hf : β ≤ 14 := by
    change log (((2:ℕ)^19:ℕ):ℝ) ≤ 14
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  constructor
  · have t : π^2 ≤ 10 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg π),t]
  · have sj : √(J:ℝ) ≤ 2^30 := by
      rw [Real.sqrt_le_iff]
      norm_num [J,r]
    have z : Price.deviation β r 16 ≤ exp (-43) := by
      unfold Price.deviation OrbitMix.rate
      apply Real.exp_le_exp.mpr
      norm_num [r]
      linarith only [hf]
    have d : (5/2:ℝ)^43 ≤ exp 43 := by
      have e := Real.exp_nat_mul 1 43
      rw [show exp 43 = exp 1 ^ (43:ℕ) by simpa only [mul_one,Nat.cast_ofNat] using e]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    apply (mul_le_mul sj z (exp_pos _).le (by positivity)).trans
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    norm_num [r]
    linarith only [d]

#print axioms bridge
#print axioms density_norm
#print axioms large_example
end LongPaths

