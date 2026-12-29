import CoarseCuts
import OrbitMix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Price the number of paths read and keep a lower bound relative
to the set mass. In this file a is the fine time step. -/
open Real MeasureTheory YM.Coercivity
open scoped ENNReal
noncomputable section
namespace Price
def deviation (β : ℝ) (r n : ℕ) :=
  exp (6*β-((r:ℝ)-4)*OrbitMix.rate n)
def minor (η : ℝ) (J : ℕ) := ((1-η)/(1+η))^J

theorem leakage (η : ℝ) (J : ℕ) (hp : 0 ≤ η) (hu : η ≤ 1) :
    1-minor η J ≤ 2*J*η := by
  have b : 0 ≤ (1-η)/(1+η) :=
    div_nonneg (sub_nonneg.mpr hu) (by positivity)
  have t : (1-η)/(1+η) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+η)).mpr (by linarith)
  have z : 1-(1-η)/(1+η) ≤ 2*η := by
    rw [sub_le_comm,le_div_iff₀ (by positivity : 0 < 1+η)]
    nlinarith [sq_nonneg η]
  unfold minor
  induction J with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ]
    have u := pow_le_one₀ b t (n:=j)
    linarith only [ih,z,mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr t)]

theorem threshold {β a m : ℝ} {r n J : ℕ}
    (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) (hj : 0 < J)
    (size : 4+16*(n:ℝ)^2*(6*β+log (8*J/(a*m))) ≤ r) :
    2*J*deviation β r n ≤ a*m/4 := by
  have np : (0:ℝ) < n := by positivity
  have jp : (0:ℝ) < J := by positivity
  have t : 6*β-((r:ℝ)-4)*OrbitMix.rate n ≤ -log (8*J/(a*m)) := by
    unfold OrbitMix.rate
    rw [mul_one_div,sub_le_comm,le_div_iff₀ (by positivity : 0 < 16*(n:ℝ)^2)]
    linarith only [size]
  have b := Real.exp_le_exp.mpr t
  rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 8*(J:ℝ)/(a*m))] at b
  unfold deviation
  exact (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 2*J)).trans
    (by right; field_simp; norm_num)

theorem priced {η t : ℝ} {J : ℕ} (h : 0 ≤ η) (hj : 0 < J)
    (size : 2*J*η ≤ t/4) (small : t ≤ 1/2) :
    η < 1 ∧ 7/8 ≤ minor η J ∧ 1-minor η J ≤ t/4 := by
  have jp : 1 ≤ (J:ℝ) := by exact_mod_cast hj
  have u : η < 1 := by nlinarith
  have d := (leakage η J h u.le).trans size
  exact ⟨u,by linarith,d⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {M : Measure (X × X)} {ν : Measure X}

theorem relative {l u : ℝ} (lh : 0 ≤ l) (uh : 0 < u)
    (h1 : μ ≤ ENNReal.ofReal u • ν)
    (h2 : ENNReal.ofReal l • ν.prod μ ≤ M) :
    CoarseCuts.Lower μ M (l/u) := by
  have d := Measure.prod_mono h1 (le_refl μ)
  rw [Measure.prod_smul_left] at d
  unfold CoarseCuts.Lower
  apply le_trans _ h2
  apply Measure.le_iff.mpr
  intro A hm
  have t := Measure.le_iff.mp d A hm
  rw [smul_apply,smul_eq_mul] at t
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  apply le_trans (mul_le_mul_right t _)
  rw [← mul_assoc,← ENNReal.ofReal_mul (div_nonneg lh uh.le), div_mul_cancel₀ _ uh.ne']

theorem branch [IsProbabilityMeasure M] {η t : ℝ} {J : ℕ}
    (h : 0 ≤ η) (hj : 0 < J) (size : 2*J*η ≤ t/4) (small : t ≤ 1/2)
    (marg : μ ≤ ENNReal.ofReal ((1+η)^J) • ν)
    (joint : ENNReal.ofReal ((1-η)^J) • ν.prod μ ≤ M)
    (cuts : (cutRatios μ M).Nonempty) (variations : (jumpRatios μ M).Nonempty) :
    7/16 ≤ conductance μ M ∧ 7/8 ≤ poincare μ M := by
  obtain ⟨u,v,_⟩ := priced h hj size small
  have d : CoarseCuts.Lower μ M (minor η J) := by
    unfold minor
    rw [div_pow]
    exact relative (pow_nonneg (sub_nonneg.mpr u.le) J) (by positivity) marg joint
  have p : 0 < minor η J := by linarith
  exact ⟨le_trans (by linarith) (CoarseCuts.phi p.le d cuts),
    v.trans (CoarseCuts.all_directions p d variations)⟩

#print axioms leakage
#print axioms threshold
#print axioms priced
#print axioms relative
#print axioms branch
end Price

