import Room
/-! A finite ordered calculation. Index 0 is the starting variance.
The same constants can be chosen before the number of rows. -/
namespace AfterStep

def subtotal (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => subtotal f n + f n

theorem telescope (r s : ℕ → ℝ) (K : ℝ) (n : ℕ)
    (step : ∀ j < n, r j ≤ r (j+1) + K * s j) :
    r 0 ≤ r n + K * subtotal s n := by
  induction n with
  | zero => simp [subtotal]
  | succ k ih =>
    rw [subtotal]
    linarith only [step k (by omega),ih (fun j hj => step j (by omega))]

theorem credits (c s y : ℕ → ℝ) (R a : ℝ) (n : ℕ)
    (row : ∀ j < n, 2*a*c j - a^2*R*s j ≤ y j) :
    2*a*subtotal c n - a^2*R*subtotal s n ≤ subtotal y n := by
  induction n with
  | zero => simp [subtotal]
  | succ k ih =>
    simp only [subtotal]
    linarith only [row k (by omega),ih (fun j hj => row j (by omega))]

theorem every_box (R K t : ℝ) (hr : 1 ≤ R) (hk : 0 < K) (ht : 0 ≤ t)
    (n : ℕ) (r s c y : ℕ → ℝ) (start : 0 ≤ r 0) (last : r n = 0)
    (step : ∀ j < n, r j ≤ r (j+1) + K*s j)
    (row : ∀ j < n, 2*(t/R)*c j - (t/R)^2*R*s j ≤ y j)
    (align : t*subtotal s n ≤ subtotal c n) :
    t^2/R * (1/K) * r 0 ≤ subtotal y n := by
  have lo : 1/K * r 0 ≤ subtotal s n := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hk,mul_comm]
    simpa only [last,zero_add] using telescope r s K n step
  apply collect hr (by positivity) start lo align ht le_rfl
  rw [← mul_assoc ((t/R)^2)]
  exact credits c s y R (t/R) n row

#print axioms telescope
#print axioms credits
#print axioms every_box
end AfterStep
