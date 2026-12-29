import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
A positive, finite sum of products below the exponential transfer kernel.
No bound on the dimension of the low-energy subspace is assumed.
-/
namespace Shifted
open Finset Real
noncomputable section

def coeff (z : ℝ) (n : ℕ) := z^n / (n.factorial : ℝ)
def series (L : ℕ) (z : ℝ) := ∑ n ∈ range L, coeff z n

theorem full (z : ℝ) : HasSum (coeff z) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem nonneg {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 ≤ coeff z n := by
  unfold coeff
  positivity

theorem tail {z : ℝ} (hz : 0 ≤ z) (L : ℕ) :
    0 ≤ exp z - series L z ∧ 2^L * (exp z - series L z) ≤ exp (2*z) := by
  have h := (full z).summable
  have h₂ := (full (2*z)).summable
  have a := h.sum_add_tsum_nat_add L
  rw [(full z).tsum_eq] at a
  have b := h₂.sum_add_tsum_nat_add L
  rw [(full (2*z)).tsum_eq] at b
  have eq : exp z - series L z = ∑' n, coeff z (n+L) := by
    unfold series
    linarith only [a]
  rw [eq]
  have H : 0 ≤ 2*z := by positivity
  refine ⟨tsum_nonneg (fun n => nonneg hz _),?_⟩
  have small : (∑' n, 2^L * coeff z (n+L)) ≤ ∑' n, coeff (2*z) (n+L) := by
    apply Summable.tsum_le_tsum _ (((summable_nat_add_iff L).2 h).mul_left _) ((summable_nat_add_iff L).2 h₂)
    intro n
    unfold coeff
    rw [mul_pow,mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_left _ _)) (by positivity)) (by positivity)
  rw [tsum_mul_left] at small
  linarith only [b,small,sum_nonneg (s:=range L) (fun n _ => nonneg H n)]

theorem relative {z B δ : ℝ} (hz : 0 ≤ z) (bound : z ≤ B) (L : ℕ)
    (budget : exp B ≤ 2^L * δ) :
    exp z - series L z ≤ δ * exp z := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^L)
  have t := (tail hz L).2
  rw [two_mul,Real.exp_add] at t
  rw [← mul_assoc]
  exact t.trans (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr bound).trans budget) (exp_pos _).le)

variable {I : Type*} [Fintype I]
def side (x : I → ℝ) (i : I × Bool) :=
  if i.2 then 1+x i.1 else 1-x i.1
def overlap (x y : I → ℝ) := ∑ i : I × Bool, side x i * side y i

omit [Fintype I] in
theorem side_pos {x : I → ℝ} (hx : ∀ i, |x i| ≤ 1) (j : I × Bool) : 0 ≤ side x j := by
  obtain ⟨a,b⟩ := abs_le.mp (hx j.1)
  unfold side
  split <;> linarith

theorem shifted_dot (x y : I → ℝ) :
    overlap x y = 2*((Fintype.card I : ℝ) + ∑ i, x i*y i) := by
  unfold overlap
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,side,ite_true,Bool.false_eq_true,ite_false]
  have h : ∀ i, (1+x i)*(1+y i)+(1-x i)*(1-y i) = 2+2*(x i*y i) := by
    intro i; ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp
  ring

def feat {J : Type*} (v : J → ℝ) {n : ℕ} (l : Fin n → J) := ∏ j, v (l j)

theorem words {J : Type*} [Fintype J] (v w : J → ℝ) (n : ℕ) :
    (∑ i, v i*w i)^n = ∑ l : Fin n → J, feat v l * feat w l := by
  rw [Fintype.sum_pow]
  simp only [Finset.prod_mul_distrib,feat]

#print axioms full
#print axioms nonneg
#print axioms tail
#print axioms relative
#print axioms side_pos
#print axioms shifted_dot
#print axioms words
end
end Shifted

