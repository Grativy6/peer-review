import Rows
/-! The first row can see its own exact difference. All other price
contributions are nonnegative, regardless of their signs. -/
noncomputable section
namespace Separate

theorem match_row (w x y : ℝ) : w*(x-y)*(x-y) = w*(x-y)^2 := by ring

theorem first_paid {R s c j : ℝ} (hr : 0 < R) (hs : 0 < s) (clear : c = s)
    (pay : Pays R s c j) : 0 < s/R ∧ s/R ≤ j := by
  have h := row_square hr hs.le pay
  refine ⟨div_pos hs hr, (div_le_iff₀ hr).mpr ?_⟩
  apply le_of_mul_le_mul_right _ hs
  rw [clear] at h
  linarith only [h]

theorem late_rows (R : ℝ) (n : ℕ) (s c j : ℕ → ℝ)
    (pay : ∀ i < n, Pays R (s i) (c i) (j i)) (i : ℕ) (hi : i<n) :
    j i ≤ addRows j n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have nn (k : ℕ) (hk : k < n+1) : 0 ≤ j k := by simpa using pay k hk 0
    rw [addRows]
    by_cases e : i=n
    · have sum (k : ℕ) (hk : k ≤ n) : 0 ≤ addRows j k := by
        induction k with
        | zero => simp [addRows]
        | succ t ht =>
          rw [addRows]
          exact add_nonneg (ht (by omega)) (nn t (by omega))
      rw [e]
      exact le_add_of_nonneg_left (sum n le_rfl)
    exact le_add_of_le_of_nonneg (ih (fun k hk => pay k (by omega)) (by omega)) (nn n (by omega))

theorem never_zero (R : ℝ) (n : ℕ) (s c j : ℕ → ℝ) (hr : 0 < R)
    (pay : ∀ i < n, Pays R (s i) (c i) (j i))
    (hit : ∃ i < n, 0 < s i ∧ c i = s i) : 0 < addRows j n := by
  obtain ⟨i,hi,hs,e⟩ := hit
  obtain ⟨a,b⟩ := first_paid hr hs e (pay i hi)
  exact a.trans_le (b.trans (late_rows R n s c j pay i hi))

#print axioms match_row
#print axioms first_paid
#print axioms late_rows
#print axioms never_zero
end Separate
end
