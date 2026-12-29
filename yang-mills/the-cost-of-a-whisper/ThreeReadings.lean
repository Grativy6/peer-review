import NoFlash
/-!
A companion vector can replace a long record of scalar moments.
The measurement at the middle time must compare the two vectors.
-/
open Filter YM.PhysicalTime YM.Wilson YM.Blocking ShortTime
open scoped Topology InnerProductSpace
noncomputable section
namespace Paired
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : ℝ → H →L[ℂ] H}

theorem defect (law : Law S) (z w : H) {t : ℝ} (ht : 0 ≤ t) :
    ‖z - S t w‖^2 = ‖z‖^2 - 2 * (inner ℂ z (S t w)).re +
      (inner ℂ w (S (t+t) w)).re := by
  rw [law.flow.add_apply _ ht _ ht,← law.sym _ ht w,norm_sub_sq (𝕜:=ℂ),
      norm_sq_eq_re_inner (𝕜:=ℂ) (S t w)]
  rfl

theorem companion (law : Law S) (z w : H) {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) :
    ‖z - S d z‖ ≤ ‖z-S t w‖ + ‖S t w - S (t+d) w‖ := by
  have step : ‖(z-S t w) - S d (z-S t w)‖ ≤ ‖z-S t w‖ :=
    (law.firm hd).complement.con _
  rw [map_sub,← law.flow.add_apply _ hd _ ht,add_comm d t] at step
  have h := (norm_add_le ((z-S t w) - (S d z - S (t+d) w)) (S t w - S (t+d) w)).trans
    (add_le_add_left step _)
  rw [show (z-S t w) - (S d z - S (t+d) w) + (S t w - S (t+d) w) = z-S d z by abel] at h
  exact h

theorem finite (law : Law S) (z w : H) {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d)
    (K : ℕ) (hk : 0 < K) (budget : (K:ℝ)*d ≤ t) :
    ‖z-S d z‖ ≤ Real.sqrt (‖z‖^2 - 2*(inner ℂ z (S t w)).re +
      (inner ℂ w (S (t+t) w)).re) + ‖w‖/Real.sqrt (K:ℝ) := by
  rw [← defect law _ _ ht,Real.sqrt_sq (norm_nonneg _)]
  apply (companion law z w ht hd).trans
  apply add_le_add_right
  rw [le_div_iff₀ (by positivity : 0 < Real.sqrt (K:ℝ))]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  exact law.lag w hd K budget

variable [CompleteSpace H] (R : H →L[ℂ] H)
    (sym : ∀ x y, inner ℂ (R x) y = inner ℂ x (R y)) (inj : Function.Injective R)
    (v : H) {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] (U : ∀ i, ℝ → V i →L[ℂ] V i)
    (p : ∀ i, Law (U i)) (z : ∀ i, V i)

include sym inj p in
theorem three (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i) (lim : Tendsto t atTop (𝓝 1))
    (mass : Tendsto (fun i => ‖z i‖^2) atTop (𝓝 (‖v‖^2)))
    (partners : ∀ x : H, ∃ w : ∀ i, V i,
      Tendsto (fun i => ‖w i‖^2) atTop (𝓝 (‖x‖^2)) ∧
      Tendsto (fun i => (inner ℂ (z i) (U i (t i) (w i))).re) atTop
        (𝓝 (inner ℂ v (R x)).re) ∧
      Tendsto (fun i => (inner ℂ (w i) (U i (t i+t i) (w i))).re) atTop
        (𝓝 (inner ℂ x (R (R x))).re))
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (dz : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun i => ‖z i - U i (d i) (z i)‖) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall
    (fun _ => lt_of_lt_of_le h (norm_nonneg _)),?_⟩
  intro ε he
  obtain ⟨x,hx⟩ := dense_approx R sym inj v he
  obtain ⟨w,b,mix,late⟩ := partners x
  have res : Tendsto (fun i => ‖z i - U i (t i) (w i)‖^2) atTop (𝓝 (‖v-R x‖^2)) := by
    have eq : ‖v-R x‖^2 = ‖v‖^2 - 2 * (inner ℂ v (R x)).re +
        (inner ℂ x (R (R x))).re := by
      rw [← sym x,norm_sub_sq (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ) (R x)]
      rfl
    simp_rw [fun i => defect (p i) (z i) (w i) (ht i),eq]
    exact (mass.sub (mix.const_mul _)).add late
  have q := res.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _)] at q
  have small := q.add (lag_limit U p w b hd dz zero_lt_one lim)
  rw [add_zero] at small
  filter_upwards [small.eventually (gt_mem_nhds hx)] with i h
  exact (companion (p i) (z i) (w i) (ht i) (hd i)).trans_lt h

#print axioms defect
#print axioms companion
#print axioms finite
#print axioms three
end Paired

