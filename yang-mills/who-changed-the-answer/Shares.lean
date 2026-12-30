import Rows
noncomputable section
namespace Separate

theorem local_floor {t a E Q W J : ℝ} (ht : 0 < t) (ha : 0 < a) (he : 0 < E)
    (size : a*E ≤ Q) (paid : t^2*W ≤ J) (eps : ℝ)
    (hz : 0 < eps) (low : J < eps*t^2*a*E) : W/Q < eps := by
  have qp := (mul_pos ha he).trans_le size
  rw [div_lt_iff₀ qp]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
  linarith only [paid,low,mul_le_mul_of_nonneg_left size (mul_pos hz (sq_pos_of_pos ht)).le]

def Quiet (J E : ℕ → ℕ → ℝ) :=
  ∀ u : ℝ, 0 < u → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k, J n k < u*E n k

theorem vanishing_share {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (E Q W J : ℕ → ℕ → ℝ) (he : ∀ n k, 0 < E n k)
    (size : ∀ n k, a * E n k ≤ Q n k)
    (paid : ∀ n k, t^2 * W n k ≤ J n k)
    (silent : Quiet J E) :
    ∀ eps : ℝ, 0 < eps → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k, W n k / Q n k < eps := by
  intro eps hz
  obtain ⟨n₀,h⟩ := silent (eps*t^2*a) (by positivity)
  exact ⟨n₀,fun n hn k => local_floor ht ha (he n k) (size n k) (paid n k) eps hz (h n hn k)⟩

#print axioms local_floor
#print axioms vanishing_share
end Separate
end
