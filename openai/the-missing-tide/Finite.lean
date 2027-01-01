import Mathlib.Tactic.Ring

/-! Signed Pascal rows restricted to positive nodes. The row of order p
    kills powers 1 through p−1, but keeps the constant and the power p. -/
namespace Stencil

def weight : ℕ → ℕ → ℤ
  | _, 0 => 1
  | 0, _+1 => 0
  | p+1, i+1 => weight p (i+1) - weight p i

def samples (p : ℕ) (f : ℕ → ℤ) (x : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => samples p f x n + weight p (n+1) * f (x+(n+1))

def diff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, x => f x
  | p+1, f, x => diff p f x - diff p f (x+1)

def mon : ℕ → ℕ → ℤ
  | 0, _ => 1
  | j+1, x => mon j x * x

private theorem outside (p i : ℕ) (h : p < i) : weight p i = 0 := by
  induction p generalizing i with
  | zero => cases i with
    | zero => exact False.elim ((Nat.lt_irrefl 0) h)
    | succ i => rfl
  | succ p ih =>
    cases i with
    | zero => exact False.elim ((Nat.not_lt_zero _) h)
    | succ i =>
      rw [weight, ih (i+1) (Nat.lt_trans (Nat.lt_succ_self p) h),
          ih i (Nat.lt_of_succ_lt_succ h), sub_zero]

private theorem step (p n : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    samples (p+1) f x (n+1) =
    samples p f x (n+1) - (f (x+1) + samples p f (x+1) n) := by
  induction n with
  | zero => simp only [samples, weight]; ring
  | succ n ih =>
    rw [samples, ih]
    rw [show samples p f x (n+2) = samples p f x (n+1) +
      weight p (n+2) * f (x+(n+2)) by rfl]
    rw [show samples p f (x+1) (n+1) = samples p f (x+1) n +
      weight p (n+1) * f (x+1+(n+1)) by rfl]
    rw [show weight (p+1) (n+2) = weight p (n+2) - weight p (n+1) by rfl]
    rw [show x+1+(n+1) = x+(n+1+1) by omega]
    ring

-- Include node zero with coefficient one to get the full difference.
theorem stencil (p : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    diff p f x = f x + samples p f x p := by
  induction p generalizing x with
  | zero => simp [diff, samples]
  | succ p ih =>
    rw [diff, ih, ih, step]
    rw [show samples p f x (p+1) = samples p f x p +
      weight p (p+1) * f (x+(p+1)) by rfl, outside p (p+1) (Nat.lt_succ_self _)]
    ring

theorem product_rule (p : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    diff (p+1) (fun i => f i * i) x =
    diff (p+1) f x * x - diff p f (x+1) * ((p : ℤ)+1) := by
  induction p generalizing x with
  | zero => simp only [diff, Nat.cast_add, Nat.cast_one, Nat.cast_zero]; ring
  | succ p ih =>
    rw [diff, ih, ih]
    rw [show diff (p+2) f x = diff (p+1) f x - diff (p+1) f (x+1) by rfl]
    rw [show diff (p+1) f (x+1) = diff p f (x+1) - diff p f (x+1+1) by rfl]
    simp only [Nat.cast_succ]
    ring

theorem vanishes (j p x : ℕ) (h : j < p) : diff p (mon j) x = 0 := by
  induction j generalizing p x with
  | zero =>
    induction p generalizing x with
    | zero => exact False.elim ((Nat.lt_irrefl 0) h)
    | succ p ih =>
      cases p with
      | zero => simp [diff, mon]
      | succ p => rw [diff, ih _ (Nat.zero_lt_succ _), ih _ (Nat.zero_lt_succ _), sub_zero]
  | succ j ih =>
    cases p with
    | zero => exact False.elim ((Nat.not_lt_zero _) h)
    | succ p =>
      have hj := Nat.lt_of_succ_lt_succ h
      change diff (p+1) (fun i => mon j i * i) x = 0
      rw [product_rule, ih _ _ (Nat.lt_succ_of_lt hj), ih _ _ hj]
      ring

theorem total (p : ℕ) (h : 0 < p) : samples p (mon 0) 0 p = -1 := by
  have e := stencil p (mon 0) 0
  rw [vanishes 0 p 0 h, mon] at e
  exact (eq_neg_of_add_eq_zero_right e.symm)

theorem annihilates (p j : ℕ) (hj : 0 < j) (h : j < p) :
    samples p (mon j) 0 p = 0 := by
  have e := stencil p (mon j) 0
  rw [vanishes j p 0 h] at e
  cases j with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hj)
  | succ j => simpa [mon] using e.symm

private theorem diagonal (p x : ℕ) : diff p (mon p) x ≠ 0 := by
  induction p generalizing x with
  | zero => simp [diff, mon]
  | succ p ih =>
    change diff (p+1) (fun i => mon p i * i) x ≠ 0
    rw [product_rule, vanishes _ _ _ (Nat.lt_succ_self p), zero_mul, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (ih _) (by omega))

theorem separates (p : ℕ) (h : 0 < p) : samples p (mon p) 0 p ≠ 0 := by
  have e := diagonal p 0
  rw [stencil] at e
  cases p with
  | zero => exact False.elim ((Nat.lt_irrefl 0) h)
  | succ p => simpa [mon] using e

end Stencil

#print axioms Stencil.stencil
#print axioms Stencil.product_rule
#print axioms Stencil.vanishes
#print axioms Stencil.total
#print axioms Stencil.annihilates
#print axioms Stencil.separates
