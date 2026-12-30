import Slice
/-! Control the concentration of the signed increments after averaging.
Zero second moments cost zero. No individual kurtosis bound is needed. -/
open MeasureTheory BothTurns
noncomputable section
namespace Pool
set_option maxHeartbeats 2000000

theorem interpolation {m a b : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (all : ∀ t : ℝ, 0 ≤ t → 3*t^2*a ≤ 2*t^3*m + b) :
    a^3 ≤ m^2*b := by
  rcases ha.eq_or_lt with h|h
  · rw [← h]; simp; positivity
  rcases hm.eq_or_lt with l|l
  · have t := all (Real.sqrt ((b+1)/a)) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity),← l,mul_zero,zero_add] at t
    field_simp at t
    linarith
  have t := all (a/m) (by positivity)
  field_simp at t
  linarith

theorem budget {m a b K : ℝ} (ha : 0 ≤ a) (h : a^3 ≤ m^2*b) :
    2*K*a ≤ K^2*m^2 + b/a := by
  rcases ha.eq_or_lt with z|z
  · rw [← z, div_zero,mul_zero,add_zero]; positivity
  have t : 2*K*a^2 ≤ K^2*m^2*a + b := by
    have v := mul_nonneg (sq_nonneg (K*m^2-a)) z.le
    by_cases hm : m = 0
    · rw [hm] at h
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at h
      exact False.elim ((not_lt_of_ge h) (by positivity))
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hm)
    linarith only [v,h]
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ z]
  linarith only [t]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

def second (w g : X → ℝ) := ∫ x, (g x)^2 / w x ∂ν
def fourth (w g : X → ℝ) := ∫ x, (g x)^4 / (w x)^3 ∂ν

theorem moment_row {w g : X → ℝ} (cw : Continuous w) (pw : ∀ x, 0 < w x)
    (cg : Continuous g) (K : ℝ) :
    2*K*second ν w g ≤ K^2*(∫ x, |g x| ∂ν)^2 + fourth ν w g / second ν w g := by
  have hi : 0 ≤ second ν w g := integral_nonneg fun x => div_nonneg (sq_nonneg _) (pw x).le
  apply budget hi
  apply interpolation (integral_nonneg fun _ => abs_nonneg _) hi
    (integral_nonneg fun x => div_nonneg (by positivity) (by have := pw x; positivity))
  intro t ht
  have c2 : Continuous (fun x => (g x)^2/w x) := (cg.pow 2).div cw fun x => (pw x).ne'
  have c4 : Continuous (fun x => (g x)^4/(w x)^3) :=
    (cg.pow 4).div (cw.pow 3) fun x => pow_ne_zero _ (pw x).ne'
  unfold second
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((int ν cg.abs).const_mul _) (int ν c4)]
  apply integral_mono ((int ν c2).const_mul _) (((int ν cg.abs).const_mul _).add (int ν c4))
  intro x
  change 3*t^2*((g x)^2/w x) ≤ 2*t^3*|g x|+(g x)^4/(w x)^3
  have hx := pw x
  have key : 0 ≤ |g x| * (|g x|+2*t*w x) * (|g x|-t*w x)^2 := by positivity
  rw [show (g x)^4 = ((g x)^2)^2 by ring,← sq_abs (g x)]
  field_simp
  linarith only [key]

theorem pooled_budget {J : Type*} [Fintype J] (w g : J → X → ℝ)
    (cw : ∀ j, Continuous (w j)) (pw : ∀ j x, 0 < w j x) (cg : ∀ j, Continuous (g j))
    {K : ℝ} (hk : 0 < K)
    (tails : (∑ j, fourth ν (w j) (g j) / second ν (w j) (g j)) ≤
      K * ∑ j, second ν (w j) (g j)) :
    (∑ j, second ν (w j) (g j)) ≤ K * ∑ j, (∫ x, |g j x| ∂ν)^2 := by
  have eq := Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => moment_row ν (cw j) (pw j) (cg j) K)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at eq
  apply le_of_mul_le_mul_left _ hk
  linarith only [eq,tails]

#print axioms interpolation
#print axioms budget
#print axioms moment_row
#print axioms pooled_budget
end Pool
