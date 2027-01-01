import Modes
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Modes Passage Filter
open scoped Topology
noncomputable section
namespace Tick
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  (z : X → ℝ) (mz : Measurable z) (pos : ∀ x, 0 ≤ z x) (hi : ∀ x, z x ≤ 1)

def mode (k : ℕ) := ∫ x, atom (z x) k ∂μ
def profile (k : ℕ) := (4/3 * mode μ z k)^2

include mz pos hi in
theorem integrable (k : ℕ) : Integrable (fun x => atom (z x) k) μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono'
  · unfold atom
    exact (((measurable_const.sub mz).div (measurable_const.add mz)).mul
      (mz.pow_const k)).aestronglyMeasurable
  · filter_upwards with x
    have h := falling (pos x) (hi x) k
    rw [Real.norm_of_nonneg h.1]
    exact h.2.1

include pos hi in
omit [IsProbabilityMeasure μ] in
theorem mode_pos (k : ℕ) : 0 ≤ mode μ z k :=
  integral_nonneg fun x => (falling (pos x) (hi x) k).1

include mz pos hi in
theorem decreasing : Antitone (profile μ z) := by
  apply antitone_nat_of_succ_le
  intro k
  have h : mode μ z (k+1) ≤ mode μ z k := integral_mono
    (integrable μ z mz pos hi _) (integrable μ z mz pos hi _)
    (fun x => (falling (pos x) (hi x) k).2.2)
  apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (mode_pos μ z pos hi _))
  exact mul_le_mul_of_nonneg_left h (by norm_num)

include mz pos hi in
theorem one : profile μ z 1 ≤ 1/16 := by
  have e : mode μ z 1 ≤ 3/16 := by
    have h := integral_mono (integrable μ z mz pos hi 1)
      (integrable_const (μ:=μ) (3/16:ℝ)) (fun x => first (pos x))
    simpa [mode] using h
  unfold profile
  nlinarith [mode_pos μ z pos hi 1]

include mz pos hi in
theorem fades : Fades (profile μ z) := by
  intro ε ep
  have lim : Tendsto (fun k : ℕ => (4/3 * (1/((k:ℝ)+1)))^2) atTop (𝓝 0) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4/3:ℝ)).pow 2)
  obtain ⟨K,h⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds ep))
  refine ⟨K, fun k hk => lt_of_le_of_lt ?_ (h k hk)⟩
  have t := integral_mono (integrable μ z mz pos hi k)
    (integrable_const (μ:=μ) (1/((k:ℝ)+1))) (fun x => tail (pos x) (hi x) k)
  have a : mode μ z k ≤ 1/((k:ℝ)+1) := by simpa [mode] using t
  apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (mode_pos μ z pos hi _))
  exact mul_le_mul_of_nonneg_left a (by norm_num)

theorem clock (a : ℕ → ℝ) (positive : ∀ i, 0 < a i)
    (fine : Tendsto a atTop (𝓝 0)) (t : ℝ) (ht : 0 < t) :
    ∀ k : ℕ, ∃ I : ℕ, ∀ i ≥ I, k ≤ ⌈t / a i⌉₊ := by
  intro k
  have lt : Tendsto (fun i => (k:ℝ)*a i) atTop (𝓝 0) := by
    simpa using fine.const_mul (k:ℝ)
  obtain ⟨I,h⟩ := eventually_atTop.1 (lt.eventually (gt_mem_nhds ht))
  refine ⟨I,fun i hi => ?_⟩
  have p := (le_div_iff₀ (positive i)).mpr (h i hi).le
  exact_mod_cast (p.trans (Nat.le_ceil (t/a i)))

variable (R : ℕ → ℕ → ℝ) (hr : ∀ i k, 0 ≤ R i k) (dr : ∀ i, Antitone (R i))
  (fixed : Fixed R (profile μ z))

include mz pos hi fixed in
theorem first_crossing (start : ∀ i, R i 0 = 1) :
    ∃ I : ℕ, ∀ i ≥ I, R i 1 < 1/2 ∧ (∀ k < 1, 1/2 < R i k) :=
  first_tick R _ fixed start ((one μ z mz pos hi).trans_lt (by norm_num))

include mz pos hi hr dr fixed in
theorem physical (a : ℕ → ℝ) (positive : ∀ i, 0 < a i)
    (fine : Tendsto a atTop (𝓝 0)) (t : ℝ) (ht : 0 < t) :
    ∀ ε > (0:ℝ), ∃ I : ℕ, ∀ i ≥ I,
      0 ≤ R i ⌈t/a i⌉₊ ∧ R i ⌈t/a i⌉₊ < ε :=
  moving R _ hr (fun _ => sq_nonneg _) dr (decreasing μ z mz pos hi)
    fixed (fades μ z mz pos hi) _ (clock a positive fine t ht)

#print axioms integrable
#print axioms mode_pos
#print axioms decreasing
#print axioms one
#print axioms fades
#print axioms clock
#print axioms first_crossing
#print axioms physical
end Tick
