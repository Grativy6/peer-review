import Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Transfer of the rank-at-most-four, weight-one estimate through the
real scalar test reduction. The graph input is an explicit hypothesis. -/
noncomputable section
open Filter
namespace TraceWindow

def Fits (g : ℝ → ℝ) (X η σ a : ℝ) : Prop :=
  ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ ∀ W : ℝ, |W| ≤ 1 →
    |g (a+shift (X^(-η)*W)) / g a - (1+u*W+v*W^2)| ≤ 7*X^(-σ)

/-- The still-external conclusion needed from one-row transport,
including the reduction from the sampled response to the graph. -/
def GraphBound (f : ℝ → ℝ) (J : ℕ) (X η σ D : ℝ) : Prop :=
  ∀ j ≤ J, ∀ a ∈ Window (2*X^(-η)) j, 1 ≤ |iteratedDeriv j f a| →
    Fits (iteratedDeriv j f) X η σ a →
    |iteratedDeriv j f a| ≤ D * (Real.log X)^4 * X^(η/2+σ)

def Cap (f : ℝ → ℝ) (J : ℕ) (X η C : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ J+3 → ∀ a ∈ Window (2*X^(-η)) j,
    |iteratedDeriv j f a| ≤ C * X^((1:ℝ)/2)

theorem log_cost {a b D : ℝ} (gap : a < b) (pos : 0 < D) :
    ∀ᶠ X : ℝ in atTop, D * (Real.log X)^4 * X^a < X^b := by
  have h := (isLittleO_log_rpow_rpow_atTop 4 (sub_pos.mpr gap)).def
    (by positivity : 0 < 1/(2*D))
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X hX x
  have xp : 0 < X := by linarith
  have z := Real.rpow_pos_of_pos xp (b-a)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos z,
      show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      abs_of_nonneg (by positivity)] at hX
  have aux : D*(Real.log X)^4 < X^(b-a) := by
    field_simp at hX
    linarith
  calc
    _ < X^(b-a)*X^a := mul_lt_mul_of_pos_right aux (Real.rpow_pos_of_pos xp a)
    _ = _ := by rw [← Real.rpow_add xp,sub_add_cancel]

theorem transfer {J : ℕ} {η σ δ ε C D : ℝ}
    (p : 0 < δ) (hη : δ < η) (hσ : σ ≤ 3*(η-δ))
    (cut : 1/2 < ε+δ*((J:ℝ)+1)) (gap : η/2+σ < ε) (he : 0 ≤ ε) (hD : 0 < D) :
    ∀ᶠ X : ℝ in atTop, ∀ f : ℝ → ℝ, Smooth f → Cap f J X η C →
      GraphBound f J X η σ D → |f 0| < X^ε := by
  have w := tendsto_rpow_neg_atTop (p.trans hη)
  have v := tendsto_rpow_atTop (sub_pos.mpr cut)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    w.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    v.eventually (eventually_gt_atTop C),log_cost gap hD] with X hx dsmall big upper
  intro f sm cap graph
  have xp : 0 < X := by linarith
  have xb : 1 ≤ X^δ := Real.one_le_rpow hx.le p.le
  have xd : 0 < X^(-η) := Real.rpow_pos_of_pos xp _
  have small : X^δ * X^(-η) ≤ 1 := by
    rw [← Real.rpow_add xp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
  by_contra! failure
  have pos := lt_of_lt_of_le (Real.rpow_pos_of_pos xp ε) failure
  have bound : C*X^((1:ℝ)/2) < |f 0| * (X^δ)^(J+1) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right failure (by positivity))
    calc
      _ < X^(ε+δ*((J:ℝ)+1)-1/2)*X^((1:ℝ)/2) :=
          mul_lt_mul_of_pos_right big (by positivity)
      _ = _ := by
        rw [← Real.rpow_add xp,sub_add_cancel,Real.rpow_add xp,
          ← Real.rpow_mul_natCast xp.le];push_cast;rfl
  obtain ⟨j,hj,a,ha,low,u,v',ul,vl,ok⟩ :=
    smooth_row sm xb xd.le dsmall.le small pos bound cap
  have one := one_le_pow₀ xb (n:=j)
  have start : |f 0| ≤ |iteratedDeriv j f a| := (le_mul_of_one_le_right pos.le one).trans low
  have h := graph j hj a ha ((Real.one_le_rpow hx.le he).trans (failure.trans start))
  apply (lt_irrefl (X^ε))
  refine lt_of_le_of_lt (failure.trans (start.trans (h ⟨u,v',ul,vl,?_⟩))) upper
  intro W hw
  apply (ok W hw).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Real.rpow_add xp,← Real.rpow_mul_natCast xp.le]
  apply Real.rpow_le_rpow_of_exponent_le hx.le
  push_cast
  linarith

#print axioms log_cost
#print axioms transfer
end TraceWindow
