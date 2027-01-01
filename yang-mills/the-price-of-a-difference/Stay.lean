import Cut
noncomputable section
namespace Difference

/-- A square weighted by the nth power of a positive transfer. -/
theorem bend (c z : ℝ) (n : ℕ) (h : 0 ≤ z) :
    0 ≤ z^(n+2)-2*c*z^(n+1)+c^2*z^n := by
  rw [show z^(n+2)-2*c*z^(n+1)+c^2*z^n = z^n*(z-c)^2 by ring]
  exact mul_nonneg (pow_nonneg h n) (sq_nonneg _)

theorem stay (u : ℕ → ℝ) (c : ℝ) (p : 0 ≤ c)
    (start : c*u 0 ≤ u 1)
    (square : ∀ n, 0 ≤ u (n+2)-2*c*u (n+1)+c^2*u n) (k : ℕ) :
    c^k * u 0 ≤ u k ∧ c*u k ≤ u (k+1) := by
  induction k with
  | zero => exact ⟨by simp, start⟩
  | succ k ih =>
    constructor
    · rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih.1 p).trans ih.2
    · linarith only [square k, mul_le_mul_of_nonneg_left ih.2 p]

theorem survivor (a v m : ℝ) (ha : 0 ≤ a)
    (vac : 2*m ≤ v) (loss : ℝ) (bound : a*(v-m) ≤ loss) :
    a*v ≤ 2*loss := by
  linarith only [mul_le_mul_of_nonneg_left vac ha,bound]

theorem choose_real (s t u v c : ℝ) (p : 0 < s+t)
    (su : 0 ≤ s) (tu : 0 ≤ t) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (low : u+v ≤ c*(s+t)) :
    (0 < s ∧ u ≤ c*s) ∨ (0 < t ∧ v ≤ c*t) := by
  rcases su.eq_or_lt with h|h
  · subst s; right; constructor <;> linarith
  rcases tu.eq_or_lt with k|k
  · subst t; left; constructor <;> linarith
  by_cases e : u ≤ c*s
  · exact Or.inl ⟨h,e⟩
  · exact Or.inr ⟨k, by linarith⟩

#print axioms bend
#print axioms stay
#print axioms survivor
#print axioms choose_real
end Difference
