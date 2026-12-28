import Mathlib

/- Separate checks of a conditional reading of the 1948 approximation.
   v in mV, collector current in mA, feedback coefficient in ohms. -/
namespace ContactReview

/-- Subtraction at one emitter current needs injectivity on the branch used. -/
theorem vertical_step {f : ℝ → ℝ} {branch : Set ℝ} (h : Set.InjOn f branch)
    (v₁ v₂ i₁ i₂ R : ℝ) (x : v₁ + R*i₁ ∈ branch) (y : v₂ + R*i₂ ∈ branch)
    (same : f (v₁ + R*i₁) = f (v₂ + R*i₂)) :
    v₂ - v₁ = R * (i₁-i₂) := by
  linarith [h x y same]

/-- The error in either of two equal voltage steps is at least the minimax cost.
    The gaps are lengths in any common unit. -/
theorem gap_bound (x y k e : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : |200 - k*x| ≤ e) (h2 : |200 - k*y| ≤ e) :
    200 * (y-x) ≤ e * (x+y) := by
  rw [abs_le] at h1 h2
  linarith [mul_le_mul_of_nonneg_right h1.2 hy, mul_le_mul_of_nonneg_right h2.1 hx]

/-- The three selected center gaps in Fig. 2 are 702, 811 and 945 half pixels. -/
def accounts (k e : ℝ) : Prop :=
  |200 - k*702| ≤ e ∧ |200 - k*811| ≤ e ∧ |200 - k*945| ≤ e

theorem print_optimum (e : ℝ) : (∃ k, accounts k e) ↔ 1800/61 ≤ e := by
  constructor
  · rintro ⟨k,h1,_,h3⟩
    linarith [gap_bound 702 945 k e (by norm_num) (by norm_num) h1 h3]
  · intro h
    refine ⟨400/1647, ?_⟩
    unfold accounts
    norm_num
    constructor
    · linarith
    constructor <;> linarith

/-- Each of four center readings may move ten pixels in either direction.
    A common vertical scale and independently enlarged gap intervals are assumed. -/
theorem print_stress (x y k e : ℝ)
    (hx : 662 ≤ x ∧ x ≤ 742) (hy : 905 ≤ y ∧ y ≤ 985)
    (h1 : |200 - k*x| ≤ e) (h2 : |200 - k*y| ≤ e) :
    32600/1647 ≤ e := by
  have bound := gap_bound x y k e (by linarith) (by linarith) h1 h2
  by_contra! small
  have hpos : 0 < x+y := by linarith
  linarith [mul_lt_mul_of_pos_right small hpos]

end ContactReview
