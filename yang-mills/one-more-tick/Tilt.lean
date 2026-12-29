import ShiftedKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
Optimize the exponential tilting step in a uniform relative Taylor bound.
The lower obstruction below concerns this approximation criterion only.
-/
open Real Finset Shifted
noncomputable section
namespace Tilt

def Budget (B ε : ℝ) (n : ℕ) : Prop :=
  ∃ q : ℝ, 1 ≤ q ∧ exp ((q-1)*B) ≤ ε*q^n

theorem at_two {B ε : ℝ} {n : ℕ} (h : exp B ≤ ε*2^n) : Budget B ε n :=
  ⟨2,by norm_num,by norm_num;exact h⟩

theorem tail_at {z q : ℝ} (hz : 0 ≤ z) (hq : 1 ≤ q) (n : ℕ) :
    q^n*(exp z-series n z) ≤ exp (q*z) := by
  have h := (full z).summable
  have k := (full (q*z)).summable
  have a := h.sum_add_tsum_nat_add n
  rw [(full z).tsum_eq] at a
  have b := k.sum_add_tsum_nat_add n
  rw [(full (q*z)).tsum_eq] at b
  have eq : exp z - series n z = ∑' j, coeff z (j+n) := by
    unfold series
    linarith only [a]
  have small : (∑' j, q^n * coeff z (j+n)) ≤ ∑' j, coeff (q*z) (j+n) := by
    apply Summable.tsum_le_tsum _ (((summable_nat_add_iff n).2 h).mul_left _)
      ((summable_nat_add_iff n).2 k)
    intro j
    unfold coeff
    rw [mul_pow,mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hq (Nat.le_add_left _ _)) (by positivity)) (by positivity)
  rw [tsum_mul_left] at small
  rw [eq]
  linarith only [small,b,sum_nonneg (s:=range n)
    (fun j _ => nonneg (mul_nonneg (zero_le_one.trans hq) hz) j)]

theorem error {B ε z : ℝ} {n : ℕ} (ok : Budget B ε n)
    (hz : 0 ≤ z) (hb : z ≤ B) :
    exp z - series n z ≤ ε*exp z := by
  obtain ⟨q,hq,p⟩ := ok
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans_le hq) n)
  apply le_trans (tail_at hz hq n)
  rw [show q*z = (q-1)*z+z by ring,Real.exp_add,← mul_assoc, mul_comm (q^n) ε]
  exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hq))).trans p) (exp_pos _).le

/-- The best q among the positive exponential tilts is n/B when n>B. -/
theorem best {B ε : ℝ} {n : ℕ} (hB : 0 < B) (he : 0 < ε) (hn : B ≤ n) :
    Budget B ε n ↔ -log ε ≤ (n:ℝ)*log (n/B)-n+B := by
  have np : 0 < (n:ℝ) := hB.trans_le hn
  have pos := div_pos np hB
  constructor
  · rintro ⟨q,hq,h⟩
    have qp := zero_lt_one.trans_le hq
    have h' := (Real.log_le_log (exp_pos _) h)
    rw [log_exp,Real.log_mul he.ne' (pow_pos qp _).ne',Real.log_pow] at h'
    have t := Real.log_le_sub_one_of_pos (div_pos qp pos)
    rw [Real.log_div qp.ne' pos.ne'] at t
    have e : (n:ℝ)*(q/(n/B)-1) = q*B-n := by field_simp
    linarith only [e,h',mul_le_mul_of_nonneg_left t np.le]
  · intro h
    refine ⟨n/B, (one_le_div hB).mpr hn,?_⟩
    rw [← Real.log_le_log_iff (exp_pos _) (mul_pos he (pow_pos pos n)),
      log_exp,Real.log_mul he.ne' (pow_pos pos _).ne',Real.log_pow]
    rw [sub_mul,div_mul_cancel₀ _ hB.ne']
    linarith

/-- A convenient common lower bound on the two Chernoff exponents. -/
theorem root_price {B u : ℝ} (hB : 0 < B) (hu : 0 < u) :
    (√u-√B)^2 ≤ u*log (u/B)-u+B := by
  have r := Real.log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr hB) (sqrt_pos.mpr hu))
  rw [log_div (sqrt_pos.mpr hB).ne' (sqrt_pos.mpr hu).ne',log_sqrt hB.le,log_sqrt hu.le] at r
  have e : u*(√B/√u-1) = √u*√B-u := by
    have p := sqrt_pos.mpr hu
    rw [mul_sub,mul_one,mul_div_assoc',sub_left_inj,div_eq_iff_mul_eq p.ne']
    linarith only [congrArg (fun x : ℝ => x*√B) (sq_sqrt hu.le)]
  rw [log_div hu.ne' hB.ne']
  linarith only [mul_le_mul_of_nonneg_left r hu.le,e,Real.sq_sqrt hB.le,Real.sq_sqrt hu.le]

theorem sufficient {B ε : ℝ} {n : ℕ} (hB : 0 < B) (he : 0 < ε) (le : ε ≤ 1)
    (cut : (√B+√(-log ε))^2 ≤ (n:ℝ)) : Budget B ε n := by
  have hn : √B+√(-log ε) ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le cut
  have l : B ≤ (n:ℝ) := by nlinarith [sqrt_nonneg B,sqrt_nonneg (-log ε),sq_sqrt hB.le]
  apply (best hB he l).mpr
  apply le_trans _ (root_price hB (hB.trans_le l))
  have non : 0 ≤ -log ε := neg_nonneg.mpr (log_nonpos he.le le)
  nlinarith only [sq_sqrt non, pow_le_pow_left₀ (sqrt_nonneg (-log ε))
    (show √(-log ε) ≤ √(n:ℝ)-√B by linarith) 2]

/-- A smaller-than-mean cutoff faces the reverse tail test. -/
theorem lower_tail {B q : ℝ} (hB : 0 ≤ B) (hq : 0 < q) (small : q ≤ 1) (n : ℕ) :
    q^n * series n B ≤ exp (q*B) := by
  have p := (full (q*B)).summable
  apply le_trans _ (le_of_eq (full (q*B)).tsum_eq)
  apply le_trans _ (p.sum_le_tsum (range n) (fun i _ => nonneg (mul_nonneg hq.le hB) i))
  unfold series
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  unfold coeff
  rw [mul_pow,mul_div_assoc']
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hq.le small (mem_range.mp hi).le) (by positivity)) (by positivity)

/-- If the polynomial already retains a given fraction at the largest
argument B, its root-degree cannot be too far below the root-mean. -/
theorem necessary {B ε : ℝ} {n : ℕ} (hB : 0 < B) (hn : 0 < n)
    (le : ε < 1)
    (kept : (1-ε)*exp B ≤ series n B) :
    √B - √(-log (1-ε)) ≤ √(n:ℝ) := by
  by_cases above : B ≤ (n:ℝ)
  · exact (sub_le_self _ (Real.sqrt_nonneg _)).trans (Real.sqrt_le_sqrt above)
  have np : 0 < (n:ℝ) := by positivity
  have qp := div_pos np hB
  have p := sub_pos.mpr le
  have k := (mul_le_mul_of_nonneg_left kept (pow_pos qp n).le).trans
    (lower_tail hB.le qp ((div_le_one hB).mpr (le_of_not_ge above)) n)
  have j := log_le_log (mul_pos (pow_pos qp n) (mul_pos p (exp_pos _))) k
  rw [log_mul (pow_pos qp n).ne' (mul_pos p (exp_pos _)).ne',
      log_mul p.ne' (exp_pos _).ne',log_pow,log_exp,log_exp,div_mul_cancel₀ _ hB.ne'] at j
  have g : (√B-√(n:ℝ))^2 ≤ -log (1-ε) := by
    linarith only [j,root_price hB np]
  linarith only [Real.le_sqrt_of_sq_le g]

#print axioms lower_tail
#print axioms necessary
#print axioms at_two
#print axioms tail_at
#print axioms error
#print axioms best
#print axioms root_price
#print axioms sufficient
end Tilt

