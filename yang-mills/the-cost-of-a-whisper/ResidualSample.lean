import PhysicalCap
/-!
Only a single return is needed once there is dense matching.
Only the deleted component evaluated on the witnesses must be quiet.
There is no operator-norm hypothesis on its entire span.
-/
open Filter YM.PhysicalTime YM.Wilson YM.Blocking
open scoped Topology InnerProductSpace
noncomputable section
namespace ResidualSample
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def signal (T : H →L[ℂ] H) (n : ℕ) (v : H) : ℝ :=
  (inner ℂ v ((T^n) v)).re

theorem factor (T : H →L[ℂ] H) {a : ℝ} (ha : 0 < a)
    (phys : ∃ ω : H, ∃ D : H →ₗ.[ℂ] H, VacuumHamiltonian T a ω D) (n : ℕ) :
    ∃ R : H →L[ℂ] H, ∀ v, signal T n v = ‖R v‖^2 := by
  obtain ⟨_,D,sa,nn,_,_,step,_⟩ := phys
  have p := ShortTime.heat_law D sa nn
  refine ⟨heatFlow D sa nn ((n:ℝ)*a/2),fun v => ?_⟩
  unfold signal
  rw [← step,semigroup_block_power p.flow ha.le]
  exact PhysicalCap.half p _ _ (by positivity)

theorem remove (T : H →L[ℂ] H) {a : ℝ} (ha : 0 < a)
    (phys : ∃ ω : H, ∃ D : H →ₗ.[ℂ] H, VacuumHamiltonian T a ω D)
    (n : ℕ) (hn : 2 ≤ n) (x y : H) :
    ‖Real.sqrt (signal T n x) - Real.sqrt (signal T n y)‖ ≤ ‖T (x-y)‖ := by
  obtain ⟨R,h⟩ := factor T ha phys n
  obtain ⟨ω,D,p⟩ := phys
  obtain ⟨sym,con⟩ := ProbeBridge.symm_norm T D ω ha p
  have b : signal T n (x-y) ≤ ‖T (x-y)‖^2 := WitnessPrice.after_two T sym con _ n hn
  rw [h] at b
  rw [h,h,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),Real.norm_eq_abs]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp b

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    [∀ i, CompleteSpace (V i)] (T : ∀ i, V i →L[ℂ] V i) (a : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (az : Tendsto a atTop (𝓝 0))
    (phys : ∀ i, ∃ ω : V i, ∃ D : V i →ₗ.[ℂ] V i, VacuumHamiltonian (T i) (a i) ω D)
    (x y : ∀ i, V i)
include ha phys az in
theorem unchanged {c : ℝ} (obs : Tendsto (gridPair T a x 1) atTop (𝓝 c))
    (quiet : Tendsto (fun i => ‖T i (x i-y i)‖) atTop (𝓝 0)) :
    Tendsto (gridPair T a y 1) atTop (𝓝 c) := by
  have pos (v : ∀ i, V i) (i : ℕ) : 0 ≤ gridPair T a v 1 i := by
    obtain ⟨R,h⟩ := factor (T i) (ha i) (phys i) (gridIndex (a i) 1)
    exact (sq_nonneg ‖R (v i)‖).trans_eq (h (v i)).symm
  have cp := ge_of_tendsto obs (Eventually.of_forall (pos x))
  have close : Tendsto (fun i => Real.sqrt (gridPair T a x 1 i) -
      Real.sqrt (gridPair T a y 1 i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ quiet
    filter_upwards [az.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i h
    have hn : 2 ≤ gridIndex (a i) 1 := by
      apply Nat.le_floor
      apply (le_div_iff₀ (ha i)).mpr
      norm_num
      linarith
    exact remove (T i) (ha i) (phys i) _ hn (x i) (y i)
  have sq := (obs.sqrt.sub close).pow 2
  simpa only [sub_sub_cancel,sub_zero,fun i => Real.sq_sqrt (pos y i),Real.sq_sqrt cp] using sq

theorem sparse_iff {f g : ℕ → ℝ} {b c : ℝ} (hf : Tendsto f atTop (𝓝 b))
    (hg : Tendsto g atTop (𝓝 c)) :
    b ≤ c ↔ ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, f i ≤ g i + ε := by
  constructor
  · intro h ε he
    exact ((hf.eventually_lt (hg.add_const ε) (by linarith)).mono
      (fun _ w => w.le)).frequently
  · intro h
    apply le_of_forall_pos_le_add
    intro ε he
    exact le_of_tendsto_of_tendsto_of_frequently hf (hg.add_const ε) (h ε he)

#print axioms factor
#print axioms remove
#print axioms unchanged
#print axioms sparse_iff
end ResidualSample

