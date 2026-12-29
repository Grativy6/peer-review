import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact controls for the centered two-mode blocks used in the reader.
The stochastic realization and the sharpness limit are given on paper. -/
namespace Bench
noncomputable section

def q (b c d x y : ℝ) := b*x^2 + 2*c*x*y + d*y^2
def one (b c d : ℝ) := q b c d 1 0
def two (b c : ℝ) := b^2 + c^2
def column (c d : ℝ) := c^2 + d^2
def safe (b c d : ℝ) := ∀ x y, q b c d x y ≤ 3/4*(x^2+y^2)

/-- The two examples have the same visible entry and the same sharp
whole-column norm bound. Only one of them is safe. -/
theorem collision :
    let b := (37:ℝ)/50
    one b 0 (1/8) = one b (1/10) (3/40) ∧
    column 0 (1/8) = column (1/10) (3/40) ∧
    column (1/10) (3/40) = (1/8:ℝ)^2 ∧
    safe b 0 (1/8) ∧ ¬safe b (1/10) (3/40) ∧
    two b (1/10) - two b 0 = 1/100 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · norm_num [one,q]
  · norm_num [column]
  · norm_num [column]
  · intro x y
    unfold q
    linarith only [sq_nonneg x,sq_nonneg y]
  · intro h
    have t := h 1 (3/20)
    norm_num [q] at t
  · norm_num [two]

theorem admissible {b : ℝ} (lo : 3/10 ≤ b) (hi : b ≤ 749/1000) (x y : ℝ) :
    0 ≤ q b 0 (1/8) x y ∧ q b 0 (1/8) x y ≤ x^2+y^2 ∧
    0 ≤ q b (1/10) (3/40) x y ∧ q b (1/10) (3/40) x y ≤ x^2+y^2 := by
  have u := mul_le_mul_of_nonneg_right lo (sq_nonneg x)
  have v := mul_le_mul_of_nonneg_right hi (sq_nonneg x)
  unfold q
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [u,v,sq_nonneg x,sq_nonneg y,sq_nonneg (2*x+y),sq_nonneg (x-y)]

/-- The exact second-reading repair for a scalar hidden block. -/
theorem block_test {b c d : ℝ} (h : d < 3/4) :
    safe b c d ↔ c^2 ≤ (3/4-b)*(3/4-d) := by
  have hp : 0 < 3/4-d := by linarith
  constructor
  · intro cert
    have u := cert (3/4-d) c
    unfold q at u
    apply le_of_mul_le_mul_left _ hp
    linarith only [u]
  · intro test x y
    unfold q
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_right test (sq_nonneg x),
      sq_nonneg ((3/4-d)*y-c*x)]

/-- A visible/hidden rotation of diag(l,k). The squared hidden overlap
is chosen to make the column norm exactly e. -/
theorem price_family {l k e : ℝ} (h : 0 ≤ k) (p : k < e) (u : e < l) :
    let w := (e^2-k^2)/(l^2-k^2)
    0 < w ∧ w < 1 ∧
    l^2*w + k^2*(1-w) = e^2 ∧
    l*(1-w)+k*w = l - (e^2-k^2)/(l+k) := by
  have d : 0 < e^2-k^2 := by nlinarith
  have f : e^2-k^2 < l^2-k^2 := by nlinarith
  have a : 0 < l^2-k^2 := d.trans f
  have b : 0 < l+k := by linarith
  dsimp only
  refine ⟨div_pos d a,(div_lt_one a).mpr f,?_,?_⟩ <;> field_simp <;> ring

#print axioms collision
#print axioms admissible
#print axioms block_test
#print axioms price_family
end
end Bench

