import WilsonClock
/-!
A control on the exponent in the speed limit. The Fourier
calculation for stationary Gaussian nearest-neighbor chains is
in the paper notes. We verify the algebra and both scaling limits
of the resulting scalar formula in Lean.
-/
open Real Filter
open scoped Topology
noncomputable section
namespace FreeClock

/-- b is beta times the mean squared flight duration. -/
def ratio (x b : ℝ) :=
  2*b*sinh x / √((1+b*cosh x)^2-b^2)

def scaled (a m : ℝ) := sinh (m*a)/a

theorem hyperbolic (x b : ℝ) :
    (1+b*cosh x)^2-b^2 = 1+2*b*cosh x+(b*sinh x)^2 := by
  rw [mul_pow b (sinh x),sinh_sq]
  ring

theorem old {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (m : ℝ) :
    ratio (m*a) (t/a) / √a =
    2*scaled a m / √(a/t^2 + 2*cosh (m*a)/t + a*(scaled a m)^2) := by
  let w := a/t^2 + 2*cosh (m*a)/t + a*(scaled a m)^2
  have eq : ((1+t/a*cosh (m*a))^2-(t/a)^2)*a = t^2*w := by
    unfold w scaled
    rw [hyperbolic]
    field_simp
  have h : 0 ≤ (1+t/a*cosh (m*a))^2-(t/a)^2 := by
    rw [hyperbolic]
    have := Real.cosh_pos (m*a)
    positivity
  unfold ratio
  have divide (x y z : ℝ) : x/y/z = x/(y*z) := by
    simp only [div_eq_mul_inv,mul_inv,mul_assoc]
  rw [divide,← sqrt_mul h,eq,sqrt_mul (sq_nonneg t),sqrt_sq ht.le]
  change 2*(t/a)*sinh (m*a)/(t*√w) = 2*scaled a m / √w
  rw [show 2*(t/a)*sinh (m*a) = t*(2*scaled a m) by unfold scaled;ring]
  exact mul_div_mul_left _ _ ht.ne'

theorem long {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (m : ℝ) :
    ratio (m*a) (t/a^2) =
    2*scaled a m / √((a/t)^2 + 2*cosh (m*a)/t + (scaled a m)^2) := by
  let w := (a/t)^2 + 2*cosh (m*a)/t + (scaled a m)^2
  have eq : (1+t/a^2*cosh (m*a))^2-(t/a^2)^2 = (t/a)^2*w := by
    unfold w scaled
    rw [hyperbolic]
    field_simp
  unfold ratio
  rw [eq,sqrt_mul (sq_nonneg _),sqrt_sq (div_pos ht ha).le]
  change 2*(t/a^2)*sinh (m*a)/((t/a)*√w) = 2*scaled a m / √w
  rw [show 2*(t/a^2)*sinh (m*a) = (t/a)*(2*scaled a m) by unfold scaled;ring]
  exact mul_div_mul_left _ _ (div_pos ht ha).ne'

variable {ι : Type*} {l : Filter ι} (a : ι → ℝ)
    (ha : ∀ i, 0 < a i) (az : Tendsto a l (𝓝 0))

include ha az in
theorem derivative (m : ℝ) : Tendsto (fun i => scaled (a i) m) l (𝓝 m) := by
  have diff : HasDerivAt (fun t : ℝ => sinh (m*t)) m 0 := by
    have k := (hasDerivAt_id' (0:ℝ)).const_mul m
    have w := (k.exp.sub (k.neg.exp)).div_const 2
    convert w using 1
    · ext x; simp [sinh_eq]
    · simp
  have l₀ : Tendsto a l (𝓝[≠] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨az,Eventually.of_forall fun i => (ha i).ne'⟩
  apply ((hasDerivAt_iff_tendsto_slope_zero.mp diff).comp l₀).congr
  intro i
  simp [scaled,div_eq_mul_inv,mul_comm]

include ha az in
theorem old_limit {t : ℝ} (ht : 0 < t) (m : ℝ) :
    Tendsto (fun i => ratio (m*a i) (t/a i)/√(a i)) l (𝓝 (2*m/√(2/t))) := by
  have c : Tendsto (fun i => cosh (m*a i)) l (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cosh.tendsto _).comp (az.const_mul m)
  have d := derivative a ha az m
  have r := ((az.div_const (t^2)).add ((c.const_mul 2).div_const t)).add (az.mul (d.pow 2))
  simp only [zero_div,mul_one,zero_add,zero_mul,add_zero] at r
  simp_rw [fun i => old (ha i) ht m]
  exact (d.const_mul 2).div r.sqrt (by positivity)

include ha az in
theorem long_limit {t : ℝ} (ht : 0 < t) (m : ℝ) :
    Tendsto (fun i => ratio (m*a i) (t/(a i)^2)) l (𝓝 (2*m/√(2/t+m^2))) := by
  have c : Tendsto (fun i => cosh (m*a i)) l (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cosh.tendsto _).comp (az.const_mul m)
  have d := derivative a ha az m
  have r := (((az.div_const t).pow 2).add ((c.const_mul 2).div_const t)).add (d.pow 2)
  simp only [zero_div,mul_one,zero_add,zero_pow (by decide : 2≠0)] at r
  simp_rw [fun i => long (ha i) ht m]
  exact (d.const_mul 2).div r.sqrt (by positivity)

#print axioms hyperbolic
#print axioms old
#print axioms long
#print axioms derivative
#print axioms old_limit
#print axioms long_limit
end FreeClock

