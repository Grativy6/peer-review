import GaussianCheck

/-!
Positive and negative calibration at the same spacings and couplings.
These are exact equality data from the earlier Gaussian example.
They are not Wilson configuration laws.
-/
open Filter Real GaussianCheck
open scoped Topology
noncomputable section
namespace GaussianPrice

def cost (a β m : ℝ) := 1/(β*(exp (m*a)-1))

theorem positive {a β m : ℝ} (ha : 0 < a) (hb : 0 < β) (hm : 0 < m) :
    0 < cost a β m := by
  have := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hm ha))
  unfold cost
  positivity

theorem signal {a β m : ℝ} (ha : 0 < a) (hb : 0 < β) (hm : 0 < m) :
    channel (β*cost a β m) = exp (-(m*a)) := by
  have q := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hm ha))
  have p := positive ha hb hm
  unfold channel
  rw [exp_neg,← one_div,div_eq_div_iff (by positivity) (exp_pos _).ne']
  have y : (β*cost a β m)*(exp (m*a)-1) = 1 := by
    unfold cost
    field_simp
  linarith only [y]

theorem both {a β m : ℝ} (ha : 0 < a) (hb : 0 < β) (hm : 0 < m) :
    1/m-a ≤ a*β*cost a β m ∧ a*β*cost a β m ≤ 1/m := by
  have q := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hm ha))
  have y : a*β*cost a β m = a/(exp (m*a)-1) := by
    unfold cost
    field_simp
  rw [y,le_div_iff₀ q,div_le_div_iff₀ q hm]
  have k := mul_le_mul_of_nonneg_right (add_one_le_exp (-(m*a))) (exp_pos (m*a)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at k
  constructor
  · rw [sub_mul,one_div,inv_mul_eq_div]
    rw [sub_le_iff_le_add,div_le_iff₀ hm]
    linarith only [k]
  · linarith only [add_one_le_exp (m*a)]

theorem calibrated {a β m : ℝ} (ha : 0 < a) (hb : 0 < β) (hm : 0 < m) :
    let B := β*cost a β m
    let r := exp (-(m*a))
    ∃ w g d : ℝ, OneFunction.Data 1 r (r^2) β (cost a β m) (profile B) (energy β B)
      w (fun _ => g) (fun _ => d) ∧ a*β*cost a β m ≤ 1/m := by
  intro B r
  obtain ⟨w,g,d,h,_⟩ := attained hb (positive ha hb hm)
  rw [signal ha hb hm] at h
  exact ⟨w,g,d,h,(both ha hb hm).2⟩

theorem limit (a β : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < β i)
    (az : Tendsto a atTop (𝓝 0)) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun i => a i*β i*cost (a i) (β i) m) atTop (𝓝 (1/m)) := by
  have l := az.const_sub (1/m)
  rw [sub_zero] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
    (fun i => (both (ha i) (hb i) hm).1) (fun i => (both (ha i) (hb i) hm).2)

theorem vanishing (a β : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < β i)
    (az : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun i => a i*β i*cost (a i) (β i) (a i)) atTop atTop := by
  have h : Tendsto (fun i => 1/a i) atTop atTop := by
    simp_rw [one_div]
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨az,Eventually.of_forall ha⟩)
  apply tendsto_atTop.2
  intro R
  filter_upwards [az.eventually (gt_mem_nhds zero_lt_one),
    h.eventually (eventually_ge_atTop (R+1))] with i small large
  exact (show R ≤ 1/a i-a i by linarith).trans ((both (ha i) (hb i) (ha i)).1)

#print axioms positive
#print axioms signal
#print axioms both
#print axioms calibrated
#print axioms limit
#print axioms vanishing
end GaussianPrice

