import JointMix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
Scalar bounds for the graph proof. The disintegration, continuous SU(2)
character calculation and enumeration of supports are hand arguments.
The field q in the ratio inequality is the mean cosine of the tilt.
-/
open Filter MeasureTheory Real Finset
open scoped Topology
noncomputable section
namespace LoopBudget

theorem ratio {β s q : ℝ} (hb : 0 < β) (hs : s ≤ 6*β)
    (moment : 3*q ≤ 2*s*(1-q)) (unit : q ≤ 1) :
    q ≤ 4*β/(1+4*β) := by
  rw [le_div_iff₀ (by positivity : 0 < 1+4*β)]
  linarith only [moment,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr unit)]

theorem degree (m : ℕ) : ((m:ℝ)+1)^2 ≤ (4:ℝ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.cast_succ,pow_succ (4:ℝ) m]
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]

theorem geometric {x : ℝ} (hx : 0 ≤ x) (small : x ≤ 1/2) (g n : ℕ) :
    (∑ j ∈ range n, x^(g+j)) ≤ 2*x^g := by
  have b (k : ℕ) : (∑ j ∈ range k, x^(g+j)) + 2*x^(g+k) ≤ 2*x^g := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,Nat.add_succ,pow_succ x (g+k)]
      linarith only [ih,mul_le_mul_of_nonneg_left small (pow_nonneg hx (g+k))]
  exact (le_add_of_nonneg_right (by positivity)).trans (b n)

theorem harmonics {u : ℝ} (hu : 0 ≤ u) (small : u ≤ 1/8) (n : ℕ) :
    (∑ j ∈ range n, (((1+j:ℕ):ℝ)+1)^2 * u^(1+j)) ≤ 8*u := by
  refine le_trans ?_ ((geometric (show 0 ≤ 4*u by positivity)
    (by linarith) 1 n).trans_eq (by ring))
  apply sum_le_sum
  intro j _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (degree _) (pow_nonneg hu _)

theorem path {u h : ℝ} (hu : 0 ≤ u) (small : u ≤ 1/8)
    (major : ℕ → ℝ)
    (terms : ∀ n, major n ≤ ∑ j ∈ range n, (((1+j:ℕ):ℝ)+1)^2 * u^(1+j))
    (lim : Tendsto major atTop (𝓝 h)) : h ≤ 8*u :=
  le_of_tendsto lim (Eventually.of_forall fun n => (terms n).trans (harmonics hu small n))

theorem removal {η : ℝ} (low : η ≤ 1/16) (k : ℕ) :
    1 ≤ (2:ℝ)^k * (1-η)^(8*k) := by
  rw [pow_mul,← mul_pow]
  apply one_le_pow₀
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15/16)
    (show 15/16 ≤ 1-η by linarith) 8
  linarith only [b]

theorem cluster {u η : ℝ} (hu : 0 ≤ u) (small : u ≤ 1/2048)
    (h : 0 ≤ η) (l : η ≤ 8*u) (n : ℕ) :
    (∑ j ∈ range n, (64:ℝ)^(4+j) * η^(4+j) * 2^(4+j)) ≤ (2048*u)^4 := by
  simp_rw [← mul_pow]
  apply le_trans (geometric (by positivity) (by linarith : 64*η*2 ≤ 1/2) 4 n)
  have b := pow_le_pow_left₀ (by positivity : 0 ≤ 64*η*2)
    (show 64*η*2 ≤ 1024*u by linarith) 4
  linarith only [b,pow_nonneg hu 4]

theorem chain (a : ℕ → ℝ) (base : a 0 ≤ 1) {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (step : ∀ j, j < n → c*a (j+1) ≤ a j) : c^n * a n ≤ 1 := by
  induction n with
  | zero => simpa using base
  | succ n ih =>
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (step n n.lt_succ_self) (pow_nonneg hc _)).trans
      (ih (fun j hj => step j (Nat.lt_succ_of_lt hj)))

theorem signal {δ r : ℝ} (hd : 0 ≤ δ) (sm : δ ≤ 1) (v : ℕ) (y : ℝ) (hy : 0 ≤ y)
    (h : r^2 ≤ (1-(1-δ^2)^v)*y^2) : r ≤ √(v:ℝ)*δ*y := by
  have b := h.trans (mul_le_mul_of_nonneg_right (JointMix.budget hd sm v).2 (sq_nonneg y))
  have w : (√(v:ℝ)*δ*y)^2 = (v:ℝ)*δ^2*y^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith only [b,w,show 0 ≤ √(v:ℝ)*δ*y by positivity]

theorem face_lower {v k u chi : ℝ} (many : v ≤ 9*k) (var : 4*k*u^8 ≤ chi) :
    4*v*u^8 ≤ 9*chi := by
  linarith only [var,mul_le_mul_of_nonneg_right many (by positivity : 0 ≤ u^8)]

#print axioms ratio
#print axioms degree
#print axioms geometric
#print axioms harmonics
#print axioms path
#print axioms removal
#print axioms cluster
#print axioms chain
#print axioms signal
#print axioms face_lower
end LoopBudget

