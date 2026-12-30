import Dual
/-! Bound every rotation by one admissible rotation using an invariant local weight.
No ratio of global density extrema appears. -/
open MeasureTheory BothTurns SiteFloor
noncomputable section
namespace AfterStep
set_option maxHeartbeats 1200000
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

def stepEnergy (w f : X → ℝ) (h : X) := ∫ x, w x * (f x - f (h*x))^2 ∂μ

omit [μ.IsHaarMeasure] in
theorem step_le {w q f : X → ℝ} {R : ℝ} (cw : Continuous w) (cq : Continuous q)
    (cf : Continuous f) (cmp : ∀ x, w x ≤ R*q x) (h : X) :
    stepEnergy μ w f h ≤ R * stepEnergy μ q f h := by
  unfold stepEnergy
  rw [← integral_const_mul]
  apply integral_mono (int μ (by fun_prop)) (int μ (by fun_prop))
  intro x
  change w x * _ ≤ R * (q x * _)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cmp x) (sq_nonneg _)

theorem compare_rotations {G : Type*} [Group G] (T : G → X)
    (mulT : ∀ g h, T (g*h) = T g*T h) (one : T 1 = 1)
    {w q f : X → ℝ} (cw : Continuous w) (cq : Continuous q) (cf : Continuous f)
    (pq : ∀ x, 0 < q x) (fix : ∀ g x, q (T g*x) = q x)
    {R : ℝ} (hr : 0 < R) (down : ∀ x, w x ≤ R*q x) (up : ∀ x, q x ≤ R*w x)
    {A : Set G} {n : ℕ} (budget : Budget A n)
    {b : ℝ} (hb : 0 ≤ b) (cap : ∀ g ∈ A, stepEnergy μ w f (T g) ≤ b) (g : G) :
    stepEnergy μ w f (T g) ≤ R^2*(n:ℝ)^2*b := by
  let F : C(X,ℂ) := ⟨fun y => ((Real.sqrt (q y) * f y : ℝ):ℂ),by fun_prop⟩
  have eq (k) : distMove μ F (T k)^2 = stepEnergy μ q f (T k) := by
    rw [dist_sq]
    apply integral_congr_ae
    filter_upwards with x
    change ‖((Real.sqrt (q x) * f x:ℝ):ℂ) - ((Real.sqrt (q (T k*x)) * f (T k*x):ℝ):ℂ)‖^2 = _
    rw [fix,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_sub,mul_pow,
      Real.sq_sqrt (pq x).le]
  have small (k) (hk : k ∈ A) : distMove μ F (T k) ≤ Real.sqrt (R*b) := by
    apply (le_abs_self _).trans
    rw [← Real.sqrt_sq_eq_abs,eq]
    exact Real.sqrt_le_sqrt ((step_le μ cq cw cf up _).trans
      (mul_le_mul_of_nonneg_left (cap k hk) hr.le))
  have bd := budget (fun k => distMove μ F (T k)) (by rw [one,SiteFloor.dist_one])
    (fun j k => by rw [mulT]; exact dist_mul μ F _ _) (Real.sqrt (R*b)) (Real.sqrt_nonneg _) small g
  have bd₂ := pow_le_pow_left₀ (show 0 ≤ distMove μ F (T g) from Real.sqrt_nonneg _) bd 2
  rw [eq,mul_pow,Real.sq_sqrt (mul_nonneg hr.le hb)] at bd₂
  apply (step_le μ cw cq cf down _).trans
  exact (mul_le_mul_of_nonneg_left bd₂ hr.le).trans_eq (by ring)

#print axioms step_le
#print axioms compare_rotations
end AfterStep
