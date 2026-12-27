import Window
import Barrier

/-! An importing client. In particular the last example keeps GraphInput
in the theorem statement. No theorem here supplies the synthetic diagram. -/
open TraceWindow Filter

example {f : ℕ → ℝ → ℝ} {J m : ℕ} {B R C : ℝ}
    (hB : 1 ≤ B) (hR : 0 ≤ R) (cont : ∀ j, Continuous (f j))
    (h : C < ‖f 0 0‖ * B^(J+1))
    (cap : ∀ j : ℕ, j ≤ J+m → ∀ a ∈ Window R j, ‖f j a‖ ≤ C) :
    ∃ j ≤ J, ∃ a, Selected f B R m j a :=
  select_row f J m (by linarith) hR cont (tail_from_cap hB h cap)

example : Plan (1/100) 1 3 367 := (by
  exact (quadratic_budget 367).mpr le_rfl)

example : ¬ Plan (1/100) 1 3 366 :=
  fun h => (by decide : ¬ 367 ≤ 366) ((quadratic_budget 366).mp h)

example : Plan (1/100) 2 5 612 := (quartic_budget 612).mpr le_rfl

example : ¬ Plan (1/100) 2 5 611 :=
  fun h => (by decide : ¬ 612 ≤ 611) ((quartic_budget 611).mp h)

example (E a b : ℝ) (h : ∀ w : ℝ, |w| ≤ 1 → |shape (1/2) w - (a+b*w)| ≤ E) :
    1/6 ≤ E := by
  have q := affine_floor (by norm_num) (by norm_num) h
  norm_num at q
  exact q

example (m : ℝ) (l : 0 ≤ m) (r : m < 256) (δ z : ℝ) (e : |δ| ≤ 1/256) :
    |⌊z+δ*m⌋-⌊z⌋| ≤ (1:ℤ) := rounding (by norm_num) l r.le e

example (i : ℕ) (h : i < 16) :
    ((Finset.range 256).filter (fun m => m / 16 = i)).card = 16 :=
  block_count (by decide) h

example (h gap scale S : ℝ) (b : Bridge h gap scale S) (s : 0 < S) :
    S ≤ 8*h*scale/gap := energy_transfer b s

example {j : ℕ} (c x : ℕ → ℝ) (s : Finset ℕ) (ψ : ℝ → ℝ) (sm : Smooth ψ) (t : ℝ) :
    iteratedDeriv j (response s c x ψ) t = response s c x (iteratedDeriv j ψ) t :=
  response_deriv s c x sm j t

example (σ D : ℝ) (a : σ < 1/100) (b : 0 < D) :
    ∀ᶠ X : ℝ in atTop, D * (Real.log X)^4 * X^σ < X^((1:ℝ)/100) := log_cost a b

example :
    ∃ η σ θ : ℝ, 0 < η ∧ η < 1 ∧ 0 < σ ∧ σ < 1 ∧ 0 < θ ∧
      2*η+4*θ < σ ∧ η/2+σ < 1/100 ∧
      ∀ C h gap K : ℝ, 0 < h → 0 < gap → 0 < K →
        ∀ᶠ X : ℝ in atTop, ∀ (s : Finset ℕ) (c x : ℕ → ℝ) (ψ : ℝ → ℝ),
          Smooth ψ → (∀ j : ℕ, j ≤ 370 → ∀ z, |iteratedDeriv j ψ z| ≤ 1) →
          (∑ i ∈ s, |c i|) ≤ C*X^((1:ℝ)/2) →
          GraphInput (response s c x ψ) 367 X η σ h gap K →
          |∑ i ∈ s, c i * ψ (x i)| < X^((1:ℝ)/100) := finite_window
