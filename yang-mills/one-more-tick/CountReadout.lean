import FiniteReader
import Mathlib.Analysis.SpecificLimits.Basic

/-!
The bank can be realized by labelled nonnegative Poisson intensities.
"energy" in FiniteReader denotes the squared input (signal) norm, not
Hamiltonian energy. The low-mode guarantee below is a quadratic-form
estimate with no spectral or physical assumption beyond the displayed bound.
-/
open MeasureTheory Real Finset Filter Shifted
open scoped Topology
noncomputable section
namespace FiniteReader
variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [Fintype I]
variable (μ : Measure X) [IsFiniteMeasure μ] (v : I → X → ℝ) (f : X → ℝ)

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] in
theorem increasing : Monotone (score μ v f) := by
  intro k l h
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro i _ _
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)

theorem converges (hv : ∀ i, Continuous (v i)) (hf : Continuous f)
    {B : ℝ} (bound : ∀ p, 0 ≤ z v p ∧ z v p ≤ B) :
    Tendsto (score μ v f) atTop (𝓝 (lag μ v f)) := by
  have low : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have u : Tendsto (fun n : ℕ => (exp B * (1/2:ℝ)^n) * energy μ v f) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (low.const_mul (exp B)).mul_const (energy μ v f)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [u.eventually (gt_mem_nhds he)] with n hn
  rw [Real.dist_eq,abs_sub_comm]
  apply lt_of_le_of_lt _ hn
  apply estimate μ v f hv hf n bound
  rw [div_pow,one_pow]
  exact le_of_eq (by field_simp)

theorem sandwich (hv : ∀ i, Continuous (v i)) (hf : Continuous f)
    (L : ℕ) {B δ : ℝ} (bound : ∀ p, 0 ≤ z v p ∧ z v p ≤ B)
    (budget : exp B ≤ 2^L*δ) :
    lag μ v f - δ*energy μ v f ≤ score μ v f L ∧ score μ v f L ≤ lag μ v f := by
  have near := estimate μ v f hv hf L bound budget
  constructor
  · linarith only [(abs_le.mp near).2]
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds (converges μ v f hv hf bound)
      ((eventually_ge_atTop L).mono fun _ h => increasing μ v f h)

theorem capture (hv : ∀ i, Continuous (v i)) (hf : Continuous f)
    (L : ℕ) {B δ t : ℝ} (bound : ∀ p, 0 ≤ z v p ∧ z v p ≤ B)
    (budget : exp B ≤ 2^L*δ)
    (slow : t*energy μ v f ≤ lag μ v f) :
    (t-δ)*energy μ v f ≤ score μ v f L := by
  linarith only [slow,(sandwich μ v f hv hf L bound budget).1]

def intensity (x : I → X → ℝ) (β : ℝ) (j : I × Bool) (u : X) :=
  √(β/2) * side (fun i => x i u) j

omit [Fintype I] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem intensity_pos (x : I → X → ℝ) (β : ℝ) (h : ∀ i u, |x i u| ≤ 1)
    (j : I × Bool) (u : X) : 0 ≤ intensity x β j u :=
  mul_nonneg (sqrt_nonneg _) (side_pos (fun i => h i u) j)

omit [Fintype I] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem intensity_cont (x : I → X → ℝ) (β : ℝ) (h : ∀ i, Continuous (x i))
    (j : I × Bool) : Continuous (intensity x β j) := by
  unfold intensity side
  cases j with
  | mk i b => cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> fun_prop

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem rate (x : I → X → ℝ) {β : ℝ} (hb : 0 ≤ β) (p : X × X) :
    z (intensity x β) p = β*((Fintype.card I:ℝ) + ∑ i, x i p.1*x i p.2) := by
  have t := shifted_dot (fun i => x i p.1) (fun i => x i p.2)
  unfold overlap at t
  have fac : ∀ j : I × Bool, intensity x β j p.1 * intensity x β j p.2 =
      β/2*(side (fun i => x i p.1) j * side (fun i => x i p.2) j) := by
    intro j
    unfold intensity
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity : 0 ≤ β/2)]
  unfold z
  simp_rw [fac]
  rw [← Finset.mul_sum,t]
  ring

/-- In fundamental SU(2), set d = number of links and use four real
coordinates per link. Supply the uniform absolute dot product bound d. -/
theorem shifted_capture (x : I → X → ℝ) {β d : ℝ} (hb : 0 ≤ β)
    (hc : ∀ i, Continuous (x i)) (hf : Continuous f)
    (dim : (Fintype.card I:ℝ) = 4*d)
    (dot : ∀ p : X × X, |∑ i, x i p.1*x i p.2| ≤ d)
    (L : ℕ) {δ t : ℝ} (budget : exp (5*β*d) ≤ 2^L*δ)
    (slow : t*energy μ (intensity x β) f ≤ lag μ (intensity x β) f) :
    (t-δ)*energy μ (intensity x β) f ≤ score μ (intensity x β) f L := by
  apply capture μ _ f (intensity_cont x β hc) hf L _ budget slow
  intro p
  rw [rate x hb,dim]
  obtain ⟨lo,hi⟩ := abs_le.mp (dot p)
  constructor
  · exact mul_nonneg hb (by linarith)
  · linarith only [mul_le_mul_of_nonneg_left hi hb]

#print axioms increasing
#print axioms converges
#print axioms sandwich
#print axioms capture
#print axioms intensity_pos
#print axioms intensity_cont
#print axioms rate
#print axioms shifted_capture
end FiniteReader

