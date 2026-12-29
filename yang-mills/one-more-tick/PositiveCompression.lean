import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Positivity couples the retained estimate and the tail estimate. Neither
commutation with the chosen projection nor an extremal eigenvector is needed.
-/
namespace PositiveCompression
open Real
open scoped InnerProductSpace

theorem combine {μ τ ε u x y s h b r : ℝ} (pm : 0 < μ) (pt : 0 < τ)
    (orth : u^2 = x^2+y^2)
    (pieces : s = h+b) (test : 0 ≤ μ^2*s-2*μ*τ*h+τ^2*r)
    (small : r ≤ μ*x^2) (tail : b ≤ ε*y*u) (budget : ε^2 ≤ τ*(τ-μ)) :
    s ≤ τ*u^2 := by
  have cm : μ ≤ τ := by
    by_contra! bad
    linarith only [budget,sq_nonneg ε,mul_neg_of_pos_of_neg pt (sub_neg.mpr bad)]
  have first : 2*τ*h ≤ μ*s+τ^2*x^2 := by
    apply le_of_mul_le_mul_left _ pm
    linarith only [test,mul_le_mul_of_nonneg_left small (sq_nonneg τ)]
  have sec : 2*τ*b ≤ τ^2*y^2 + ε^2*u^2 := by
    linarith only [mul_le_mul_of_nonneg_left tail pt.le,sq_nonneg (τ*y-ε*u)]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 2*τ-μ)
  linarith only [first,sec,congrArg (fun q : ℝ => 2*τ*q) pieces,
    congrArg (fun q : ℝ => τ^2*q) orth,mul_le_mul_of_nonneg_right budget (sq_nonneg u)]

theorem step_budget {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ 1/2) :
    (t/2)^2 ≤ exp (-t)*(exp (-t)-(1-t)) := by
  have h := Real.exp_bound (x:=-t) (n:=5) (by rw [abs_neg,abs_of_nonneg ht];linarith)
    (by decide)
  rw [abs_neg t,abs_of_nonneg ht] at h
  have q := (abs_le.mp h).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at q
  have est : 1-t+(5/12)*t^2 ≤ exp (-t) := by
    linarith only [q,mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith),
      mul_nonneg (show 0 ≤ t^4 by positivity) (show 0 ≤ 25-6*t by linarith)]
  have lo : 3/5 ≤ exp (-t) := by
    linarith only [est,sq_nonneg (t-1/2),hs]
  have slack : 5/12*t^2 ≤ exp (-t)-(1-t) := by linarith
  linarith only [mul_le_mul lo slack (by positivity) (exp_pos _).le]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
theorem tested (S : V →L[ℂ] V)
    (symm : ∀ v w, inner ℂ (S v) w = inner ℂ v (S w))
    (pos : ∀ v, 0 ≤ (inner ℂ v (S v)).re)
    (u x : V) (μ τ : ℝ) :
    0 ≤ μ^2*(inner ℂ u (S u)).re-2*μ*τ*(inner ℂ x (S u)).re+
      τ^2*(inner ℂ x (S x)).re := by
  have p := pos ((μ:ℂ) • u-(τ:ℂ) • x)
  have eq : (inner ℂ u (S x)).re = (inner ℂ x (S u)).re := by
    rw [← symm u x]
    exact inner_re_symm (𝕜 := ℂ) (S u) x
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at p
  rw [eq] at p
  linarith only [p]

theorem bound (S : V →L[ℂ] V)
    (symm : ∀ v w, inner ℂ (S v) w = inner ℂ v (S w))
    (pos : ∀ v, 0 ≤ (inner ℂ v (S v)).re)
    (u x y : V) (add : x+y=u) (orth : inner ℂ x y = 0)
    {μ τ ε : ℝ} (pm : 0 < μ) (pt : 0 < τ)
    (low : (inner ℂ x (S x)).re ≤ μ*‖x‖^2)
    (tail : ‖S y‖ ≤ ε*‖y‖) (budget : ε^2 ≤ τ*(τ-μ)) :
    (inner ℂ u (S u)).re ≤ τ*‖u‖^2 := by
  have ns : ‖u‖^2 = ‖x‖^2+‖y‖^2 := by
    rw [← add]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y orth
  have split : (inner ℂ u (S u)).re =
      (inner ℂ x (S u)).re + (inner ℂ (S y) u).re := by
    rw [symm y u, ← Complex.add_re,← inner_add_left,add]
  have b := (Complex.re_le_norm (inner ℂ (S y) u)).trans
    ((norm_inner_le_norm (S y) u).trans (mul_le_mul_of_nonneg_right tail (norm_nonneg u)))
  exact combine pm pt ns split (tested S symm pos u x μ τ) low b budget

#print axioms combine
#print axioms step_budget
#print axioms tested
#print axioms bound
end PositiveCompression

