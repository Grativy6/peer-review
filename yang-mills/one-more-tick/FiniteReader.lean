import ShiftedKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FunProp

/-!
A finite positive feature bank for a continuous compact state space.
The symmetric measure is exp(z(x,y)) dμ(x)dμ(y), not assumed normalized.
The same theorem applies with a ground-state weight absorbed into μ.
-/
namespace FiniteReader
open Shifted Real MeasureTheory Finset
noncomputable section
variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [Fintype I]
variable (μ : Measure X) [IsFiniteMeasure μ] (v : I → X → ℝ) (f : X → ℝ)

def z (p : X × X) := ∑ i, v i p.1 * v i p.2
def obs {n : ℕ} (l : Fin n → I) (x : X) := f x * ∏ j, v (l j) x
def score (L : ℕ) : ℝ :=
  ∑ n ∈ range L, (∑ l : Fin n → I, (∫ x, obs v f l x ∂μ)^2) / (n.factorial : ℝ)
def lag : ℝ := ∫ p : X × X, exp (z v p) * (f p.1 * f p.2) ∂μ.prod μ
def energy : ℝ := ∫ p : X × X, exp (z v p) * ((f p.1 ^ 2 + f p.2 ^ 2)/2) ∂μ.prod μ

theorem one_degree (hv : ∀ i, Continuous (v i)) (hf : Continuous f) (n : ℕ) :
    (∫ p : X × X, coeff (z v p) n * (f p.1 * f p.2) ∂μ.prod μ) =
      (∑ l : Fin n → I, (∫ x, obs v f l x ∂μ)^2) / (n.factorial : ℝ) := by
  have e : ∀ p : X × X, coeff (z v p) n * (f p.1*f p.2) =
      (∑ l : Fin n → I, obs v f l p.1 * obs v f l p.2) / (n.factorial : ℝ) := by
    intro p
    unfold coeff z
    rw [words (fun i => v i p.1) (fun i => v i p.2) n,div_mul_eq_mul_div,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    unfold obs feat
    ring
  simp_rw [e]
  rw [integral_div,integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [integral_prod_mul (obs v f l) (obs v f l),sq]
  · intro l _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold obs
    fun_prop

theorem bank (hv : ∀ i, Continuous (v i)) (hf : Continuous f) (L : ℕ) :
    (∫ p : X × X, series L (z v p) * (f p.1 * f p.2) ∂μ.prod μ) = score μ v f L := by
  unfold score series
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun n _ => one_degree μ v f hv hf n
  · intro n _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold coeff z
    fun_prop

/-- Pair estimates, allowing signed test functions. -/
theorem at_pair {a b t u δ : ℝ} (hu : 0 ≤ t-u) (hl : t-u ≤ δ*t) :
    |t*(a*b)-u*(a*b)| ≤ δ*(t*((a^2+b^2)/2)) := by
  rw [← sub_mul, abs_mul,abs_of_nonneg hu]
  have q : |a*b| ≤ (a^2+b^2)/2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (a-b),sq_nonneg (a+b)]
  exact (mul_le_mul_of_nonneg_left q hu).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hl (by positivity))

theorem estimate (hv : ∀ i, Continuous (v i)) (hf : Continuous f)
    (L : ℕ) {B δ : ℝ} (range_z : ∀ p, 0 ≤ z v p ∧ z v p ≤ B)
    (budget : exp B ≤ 2^L*δ) :
    |lag μ v f - score μ v f L| ≤ δ * energy μ v f := by
  have ok : ∀ a : X × X → ℝ, Continuous a → Integrable a (μ.prod μ) :=
    fun _ ha => ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : Continuous (z v) := by unfold z; fun_prop
  have ht : Continuous (fun p : X × X => series L (z v p)) := by
    unfold series coeff
    fun_prop
  have h1 := ok (fun p => exp (z v p) * (f p.1*f p.2)) (by fun_prop)
  have h2 := ok (fun p => series L (z v p) * (f p.1*f p.2)) (by fun_prop)
  have h3 := ok (fun p => δ*(exp (z v p) * ((f p.1^2+f p.2^2)/2))) (by fun_prop)
  rw [← bank μ v f hv hf L]
  unfold lag energy
  rw [← integral_sub h1 h2,← integral_const_mul]
  apply le_trans (abs_integral_le_integral_abs)
  apply integral_mono (h1.sub h2).abs h3
  intro p
  exact at_pair (tail (range_z p).1 L).1
    (relative (range_z p).1 (range_z p).2 L budget)

#print axioms one_degree
#print axioms bank
#print axioms at_pair
#print axioms estimate
end
end FiniteReader

