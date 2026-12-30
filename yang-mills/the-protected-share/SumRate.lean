import Ratios
/-! Costs of different signs can be paid separately. -/
namespace Guard
theorem row_bill {s c q j t R : ℝ} (hr : 0 < R)
    (bound : q ≤ R*s) (pay : ∀ k : ℝ, 2*k*c - k^2*q ≤ j)
    (ht : 0 ≤ t) (good : t*s ≤ |c|) :
    t^2*s ≤ R*j := by
  apply strong_row ht good
  intro k
  have d := pay (k/R)
  apply (le_trans _ (mul_le_mul_of_nonneg_left d hr.le))
  have low := mul_le_mul_of_nonneg_left bound (sq_nonneg k)
  field_simp
  linarith only [low]

theorem summed {s c q j : ℕ → ℝ} (n : ℕ) {R t : ℝ} (hr : 0 < R) (ht : 0 ≤ t)
    (inputs : ∀ i < n, q i ≤ R*s i ∧
      (∀ k : ℝ, 2*k*c i - k^2*q i ≤ j i) ∧ t*s i ≤ |c i|) :
    t^2 * ∑ i ∈ Finset.range n, s i ≤ R * ∑ i ∈ Finset.range n, j i := by
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨b,p,g⟩ := inputs i (Finset.mem_range.mp hi)
  exact row_bill hr b p ht g

theorem reaches {a E R J M t d : ℝ} (hr : 0 < R)
    (paid : t^2*M ≤ R*J) (needed : d*a*E*R ≤ t^2*M) :
    d*a*E ≤ J := by
  apply le_of_mul_le_mul_left _ hr
  exact (mul_comm _ _).le.trans (needed.trans paid)

#print axioms row_bill
#print axioms summed
#print axioms reaches
end Guard
