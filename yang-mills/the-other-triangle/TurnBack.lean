import Across

/-!
One smoothed vector on each finite lattice. A cost on the last
pair controls the earlier returns by log convexity. No operator
norm estimate on invisible directions is needed.
-/
open Real YM.Wilson YM.PhysicalTime YM.Blocking
open scoped InnerProductSpace
noncomputable section
namespace TurnBack

theorem backwards (c : ℕ → ℝ) (nn : ∀ j, 0 ≤ c j)
    (lc : ∀ j, c (j+1)^2 ≤ c j * c (j+2))
    (q : ℝ) (pos : 0 < q) {n : ℕ} (endcap : c (n+2) ≤ q^2*c n) :
    ∀ j ≤ n, c (j+1) ≤ q*c j := by
  have last : c (n+1) ≤ q*c n := by
    have b := (lc n).trans (mul_le_mul_of_nonneg_left endcap (nn n))
    apply (sq_le_sq₀ (nn _) (mul_nonneg pos.le (nn _))).mp
    exact b.trans_eq (by ring)
  intro j hj
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hj
  clear endcap hj
  induction d generalizing j with
  | zero => simpa [hd] using last
  | succ d ih =>
    have l := ih (j+1) (by omega)
    by_cases zero : c (j+1) = 0
    · rw [zero]
      exact mul_nonneg pos.le (nn _)
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (nn (j+1)) (Ne.symm zero))
    linarith only [lc j,mul_le_mul_of_nonneg_left l (nn j)]

theorem consecutive (c : ℕ → ℝ) (q : ℝ) (pos : 0 < q) {n : ℕ}
    (step : ∀ j ≤ n, c (j+1) ≤ q*c j) (k l : ℕ) (up : k ≤ l) (down : l ≤ n+1) :
    c l ≤ c k * q^(l-k) := by
  induction l,up using Nat.le_induction with
  | base => simp
  | succ l h ih =>
    apply (step l (by omega)).trans
    apply (mul_le_mul_of_nonneg_left (ih (by omega)) pos.le).trans
    rw [show l+1-k=l-k+1 by omega,pow_succ]
    right
    ring

theorem price {a b m : ℝ} (hb : 0 ≤ b)
    (h : m*a*(1+4*b) ≤ 3) : exp (-Across.speed b) ≤ exp (-m*a)^2 := by
  rw [← exp_nat_mul,exp_le_exp]
  unfold Across.speed
  push_cast
  rw [neg_div',div_le_iff₀ (by positivity : 0 < 1+4*b)]
  linarith only [h]

theorem rounding {a : ℝ} (ha : 0 < a) :
    ⌈1/a⌉₊ ≤ ⌈2/a⌉₊ ∧ ⌈2/a⌉₊ ≤ 2*⌈1/a⌉₊ ∧
      1-a ≤ a*((⌈2/a⌉₊ - ⌈1/a⌉₊ : ℕ):ℝ) := by
  have h := Nat.ceil_mono (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) ha.le)
  have b := (div_le_iff₀ ha).mp (Nat.le_ceil (1/a))
  have t := (div_le_iff₀ ha).mp (Nat.le_ceil (2/a))
  refine ⟨h, Nat.ceil_le.mpr ((div_le_iff₀ ha).mpr ?_),?_⟩
  · push_cast
    linarith
  · have x := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (div_nonneg zero_le_one ha.le)) ha
    rw [add_mul,div_mul_cancel₀ _ ha.ne',one_mul] at x
    rw [Nat.cast_sub h]
    linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (z : H)
def returnAt (k : ℕ) := (inner ℂ z ((T^k) z)).re

theorem moments (R : H →L[ℂ] H) (sym : ∀ x y, inner ℂ (R x) y = inner ℂ x (R y))
    (sq : R^2=T) (j : ℕ) : returnAt T z j = ‖(R^j) z‖^2 := by
  unfold returnAt
  rw [← sq,← pow_mul,two_mul,pow_add,mul_apply_eq_comp,
      ← ShortTime.symmetric_power _ sym,norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

theorem convex (R : H →L[ℂ] H) (sym : ∀ x y, inner ℂ (R x) y = inner ℂ x (R y))
    (sq : R^2=T) (j : ℕ) :
    returnAt T z (j+1)^2 ≤ returnAt T z j * returnAt T z (j+2) := by
  have h : (inner ℂ ((R^j) z) ((R^(j+2)) z)).re = ‖(R^(j+1)) z‖^2 := by
    rw [pow_succ' R (j+1),mul_apply_eq_comp,← sym,← mul_apply_eq_comp,← pow_succ',
        norm_sq_eq_re_inner (𝕜:=ℂ)]
    rfl
  have b := (Complex.re_le_norm _).trans
    (norm_inner_le_norm (𝕜:=ℂ) ((R^j) z) ((R^(j+2)) z))
  rw [h] at b
  simp_rw [moments T z R sym sq]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) b 2

theorem twice (sym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) (k : ℕ) :
    returnAt T z (2*k) = ‖(T^k) z‖^2 := by
  unfold returnAt
  rw [two_mul,pow_add,mul_apply_eq_comp,← ShortTime.symmetric_power _ sym,
      norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

#print axioms backwards
#print axioms consecutive
#print axioms price
#print axioms rounding
#print axioms moments
#print axioms convex
#print axioms twice
end TurnBack

