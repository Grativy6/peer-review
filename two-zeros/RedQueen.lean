import Monolithic102.Formalized
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Sqrt

/-! Read-only client of Matthew Chenoweth Wright's Monolithic102 package.
    The catalogue-to-mathematics transcription below is a reviewer choice.
    No source file is modified. -/
open Monolithic102
namespace RedQueen

/-- Literal real RHS of ME-062. Throughout, r denotes the rate of D. -/
noncomputable def source (a c k b d g r : ℝ) : ℝ :=
  a * c * (1 - c / k) - b * d + g * r

/-- Same numerical parameters, integer inputs embedded in the reals. -/
theorem discrepancy (a c k b d g r : ℤ) (hk : (k : ℝ) ≠ 0) :
    (k : ℝ) * ((ME062.redQueenRhs a c k b d g r : ℝ) - source a c k b d g r)
      = (a : ℝ) * c * (k-c) * (k-1) := by
  unfold ME062.redQueenRhs source
  push_cast
  field_simp
  ring

/-- If the helper's coefficient is the source coefficient divided by K,
    this mapping is exact on the integer inputs it can represent. -/
theorem parameter_reading (a c k b d g r : ℤ) (hk : (k : ℝ) ≠ 0) :
    (ME062.redQueenRhs a c k b d g r : ℝ) =
      source ((a : ℝ) * k) c k b d g r := by
  unfold ME062.redQueenRhs source
  push_cast
  field_simp
  ring

/-- If the helper is to store a numerator, scale BOTH forcing terms by K.
    This keeps the canonical parameters unchanged and avoids integer division. -/
theorem numerator_reading (a c k b d g r : ℤ) (hk : (k : ℝ) ≠ 0) :
    (ME062.redQueenRhs a c k (k*b) d (k*g) r : ℝ) =
      (k : ℝ) * source a c k b d g r := by
  unfold ME062.redQueenRhs source
  push_cast
  field_simp
  ring

/-- For every integer K≥2 this helper reports a stationary point at C=1,
    D=K−1, with unit gains and constant disorder. -/
theorem stationary_helper (k : ℤ) :
    ME063.equilibrium (ME062.redQueenRhs 1 1 k 1 (k-1) 1 0) := by
  simp [ME063.equilibrium, ME062.redQueenRhs]

/-- With the same parameters the canonical real equation has NO stationary point. -/
theorem strict_decline (k c : ℝ) (hk : 2 ≤ k) :
    source 1 c k 1 (k-1) 1 0 < 0 := by
  have hp : 0 < k := by linarith
  have h : 4*k * source 1 c k 1 (k-1) 1 0 =
      -((2*c-k)^2 + k*(3*k-4)) := by
    unfold source
    field_simp
    ring
  have hpos : 0 < k * (3*k-4) := mul_pos hp (by linarith)
  by_contra! hnon
  have hz := mul_nonneg (by linarith : 0 ≤ 4*k) hnon
  linarith [sq_nonneg (2*c-k)]

theorem unit_test :
    ME063.equilibrium (ME062.redQueenRhs 1 1 2 1 1 1 0) ∧
    source 1 1 2 1 1 1 0 = -(1/2 : ℝ) ∧
    (∀ c : ℝ, source 1 c 2 1 1 1 0 < 0) ∧
    source 2 1 2 1 1 1 0 = 0 := by
  refine ⟨stationary_helper 2, ?_, ?_, ?_⟩
  · norm_num [source]
  · intro c
    convert strict_decline 2 c (by norm_num) using 2
    norm_num
  · norm_num [source]

/-- Additional question only: if C is restricted to [0,K], the real-valued
    threshold also needs a lower bound. This restriction is not in ME-062. -/
theorem bounded_equilibrium (a k b d g r : ℝ) (ha : 0 < a) (hk : 0 < k) :
    (∃ c : ℝ, 0 ≤ c ∧ c ≤ k ∧ source a c k b d g r = 0) ↔
      0 ≤ b*d - g*r ∧ b*d - g*r ≤ a*k/4 := by
  let s := b*d - g*r
  have sq (c : ℝ) : (k/a) * source a c k b d g r =
      k^2/4 - s*k/a - (c-k/2)^2 := by
    unfold source s
    field_simp
    ring
  have q : 0 < k/a := div_pos hk ha
  constructor
  · rintro ⟨c, hc, hck, hz⟩
    have hm := sq c
    rw [hz, mul_zero] at hm
    change 0 ≤ s ∧ s ≤ a*k/4
    constructor
    · have hp : 0 ≤ a*c*(1-c/k) :=
        mul_nonneg (mul_nonneg ha.le hc) (sub_nonneg.mpr ((div_le_one hk).mpr hck))
      unfold source at hz
      unfold s
      linarith
    · apply (mul_le_mul_iff_of_pos_right q).mp
      have e : a*k/4*(k/a) = k^2/4 := by field_simp; ring
      rw [e, ← mul_div_assoc]
      linarith [sq_nonneg (c-k/2)]
  · rintro ⟨low, high⟩
    have upper : s*k/a ≤ k^2/4 := by
      apply (div_le_iff₀ ha).mpr
      unfold s
      nlinarith [mul_le_mul_of_nonneg_right high hk.le]
    let x := Real.sqrt (k^2/4 - s*k/a)
    have hx : x^2 = k^2/4 - s*k/a := Real.sq_sqrt (sub_nonneg.mpr upper)
    have nonneg : 0 ≤ s*k/a := div_nonneg (mul_nonneg low hk.le) ha.le
    refine ⟨x+k/2, add_nonneg (Real.sqrt_nonneg _) (by linarith), ?_, ?_⟩
    · nlinarith [sq_nonneg (x-k/2)]
    · apply (mul_eq_zero.mp (show (k/a) * source a (x+k/2) k b d g r = 0 from ?_)).resolve_left q.ne'
      rw [sq, add_sub_cancel_right, hx, sub_self]

theorem three_signs :
    ME062.redQueenRhs 4 1 2 1 1 1 0 = 3 ∧ source 4 1 2 1 1 1 0 = 1 ∧
    ME062.redQueenRhs 6 1 2 1 3 1 0 = 3 ∧ source 6 1 2 1 3 1 0 = 0 ∧
    ME062.redQueenRhs 8 1 2 1 5 1 0 = 3 ∧ source 8 1 2 1 5 1 0 = -1 ∧
    ¬ ME063.equilibrium (ME062.redQueenRhs 6 1 2 1 3 1 0) := by
  norm_num [source, ME062.redQueenRhs, ME063.equilibrium]

/-- Even with every coefficient fixed there is a collision at the output 11. -/
theorem fixed_coefficients :
    ME062.redQueenRhs 4 1 4 1 1 1 0 = 11 ∧ source 4 1 4 1 1 1 0 = 2 ∧
    ME062.redQueenRhs 4 2 4 1 5 1 0 = 11 ∧ source 4 2 4 1 5 1 0 = -1 := by
  norm_num [source, ME062.redQueenRhs]

/-- An output-only readout cannot recover the source test on all these inputs.
    The full tuple of parameters and state is a different observation. -/
theorem no_growth_reader :
    ¬ ∃ decode : ℤ → Prop, ∀ c d : ℤ, 0 < c → c < 4 → 0 < d →
      (decode (ME062.redQueenRhs 4 c 4 1 d 1 0) ↔ 0 < source 4 c 4 1 d 1 0) := by
  rintro ⟨decode, h⟩
  have a := h 1 1 (by decide) (by decide) (by decide)
  have b := h 2 5 (by decide) (by decide) (by decide)
  norm_num [source, ME062.redQueenRhs] at a b
  exact b a

#print axioms discrepancy
#print axioms parameter_reading
#print axioms numerator_reading
#print axioms stationary_helper
#print axioms strict_decline
#print axioms unit_test
#print axioms bounded_equilibrium
#print axioms three_signs
#print axioms fixed_coefficients
#print axioms no_growth_reader
end RedQueen
