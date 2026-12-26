import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The finite sum in the proof of the Premo halving law. Put D = n - 2.
A pair contains a move and its reverse. At equal windings the two
contributions cancel. Orient each unequal pair from lower to higher.
The circular deck interpretation and the counting of lifts are in PROOFS.md.
-/
noncomputable section
open Finset Filter Topology
namespace Riffle

def row (D : ℕ) (w x : ℝ) : ℝ :=
  ∏ j ∈ range (D + 1), (1 + (↑j + 1 - w) * x)

def core (D : ℕ) (w x : ℝ) : ℝ :=
  ∏ j ∈ range D, (1 + (↑j + 1 - w) * x)

theorem adjacent (D : ℕ) (w x : ℝ) :
    row D w x - row D (w + 1) x = (↑D + 1) * x * core D w x := by
  unfold row core
  rw [prod_range_succ, prod_range_succ' (fun j : ℕ => 1 + (↑j + 1 - (w + 1)) * x)]
  have h (j : ℕ) : 1 + ((↑(j+1) : ℝ) + 1 - (w+1))*x = 1 + (↑j+1-w)*x := by
    push_cast
    ring
  simp only [h, Nat.cast_zero]
  ring

theorem reflect (D : ℕ) (w x : ℝ) :
    core D (↑D + 1 - w) x = core D w (-x) := by
  unfold core
  rw [← prod_range_reflect (fun j : ℕ => 1 + (↑j + 1 - (↑D + 1 - w)) * x)]
  refine prod_congr rfl ?_
  intro j hj
  have lt := mem_range.mp hj
  rw [Nat.cast_sub (by omega : j ≤ D - 1), Nat.cast_sub (by omega : 1 ≤ D)]
  push_cast
  ring

/-- Pairing over all directed moves before choosing one orientation per pair. -/
theorem pair_sum {E : Type} [Fintype E] (undo : E ≃ E) (p q d : E → ℝ)
    (rev : ∀ i, p (undo i) = q i) (neg : ∀ i, d (undo i) = -d i) :
    2 * (∑ i, p i * d i) = ∑ i, (p i - q i) * d i := by
  have h := Equiv.sum_comp undo (fun i => p i * d i)
  simp only [rev, neg, mul_neg, sum_neg_distrib] at h
  simp only [sub_mul, sum_sub_distrib]
  linarith

/-- One representative per pair. Mass includes 1/(n-1)!.
Only increases in winding require a sign on the change in success. -/
structure Pairs (E : Type) where
  lower : E → ℝ
  rises : E → Bool
  mass : E → ℝ
  change : E → ℝ
  mass_ok : ∀ i, 0 ≤ mass i
  rank_ok : ∀ i, rises i = true → 0 ≤ change i
  strict : ∃ i, rises i = true ∧ 0 < mass i ∧ 0 < change i

namespace Pairs
variable {E : Type} [Fintype E] (g : Pairs E)

def gain (D : ℕ) (i : E) : ℝ :=
  if g.rises i then g.mass i * (↑D + 1) * g.change i else 0

def advantage (D : ℕ) (x : ℝ) : ℝ :=
  ∑ i, g.mass i * (row D (g.lower i) x * g.change i +
    row D (if g.rises i then g.lower i + 1 else g.lower i) x * (-g.change i))

def slope (D : ℕ) (x : ℝ) : ℝ :=
  ∑ i, g.gain D i * core D (g.lower i) x

theorem factor (D : ℕ) (x : ℝ) :
    g.advantage D x = x * g.slope D x := by
  unfold advantage slope
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i _
  cases h : g.rises i
  · simp [h, gain]
  · simp only [gain, h, if_true]
    have q := adjacent D (g.lower i) x
    rw [sub_eq_iff_eq_add.mp q]
    ring

theorem first_positive (D : ℕ) : 0 < g.slope D 0 := by
  simp only [slope, core, mul_zero, add_zero, prod_const_one, mul_one]
  apply sum_pos'
  · intro i _
    unfold gain
    split
    · exact mul_nonneg (mul_nonneg (g.mass_ok i) (by positivity)) (g.rank_ok i ‹_›)
    · exact le_rfl
  · obtain ⟨i, hi, hm, hc⟩ := g.strict
    exact ⟨i, mem_univ _, by rw [gain, if_pos hi]; exact mul_pos (mul_pos hm (by positivity)) hc⟩

theorem slope_limit (D : ℕ) :
    Tendsto (fun m : ℕ => g.slope D ((1/2 : ℝ)^m)) atTop (𝓝 (g.slope D 0)) := by
  have h : Tendsto (fun m : ℕ => (1/2 : ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold slope core
  apply tendsto_finsetSum
  intro i _
  apply Tendsto.const_mul
  apply tendsto_finsetProd
  intro j _
  exact tendsto_const_nhds.add (h.const_mul _)

theorem halving (D : ℕ) :
    Tendsto (fun m : ℕ => g.advantage D ((1/2 : ℝ)^(m+1)) /
      g.advantage D ((1/2 : ℝ)^m)) atTop (𝓝 (1/2 : ℝ)) := by
  have h := g.slope_limit D
  have h' := h.comp (tendsto_add_atTop_nat 1)
  have pos := g.first_positive D
  have q := ((h'.const_mul (1/2 : ℝ)).div h pos.ne')
  rw [mul_div_cancel_right₀ _ pos.ne'] at q
  refine q.congr' (Eventually.of_forall fun m => ?_)
  change (1/2 : ℝ) * g.slope D ((1/2 : ℝ)^(m+1)) / g.slope D ((1/2 : ℝ)^m) = _
  dsimp only
  rw [factor, factor, pow_succ (1/2 : ℝ) m, mul_assoc,
      mul_div_mul_left _ _ (by positivity : (1/2 : ℝ)^m ≠ 0)]

/-- For k = n/2 the mirror of a move, run backwards, is again an
upward move. Its score gain is unchanged and its lower winding is n-1-w. -/
theorem odd (D : ℕ) (mirror : E ≃ E)
    (same : ∀ i, g.gain D (mirror i) = g.gain D i)
    (wind : ∀ i, g.rises i = true → g.lower (mirror i) = ↑D + 1 - g.lower i)
    (x : ℝ) : g.advantage D (-x) = -g.advantage D x := by
  have h : g.slope D x = g.slope D (-x) := by
    unfold slope
    rw [← Equiv.sum_comp mirror]
    refine sum_congr rfl ?_
    intro i _
    rw [same]
    cases h : g.rises i
    · simp [gain, h]
    · rw [wind i h, reflect]
  rw [factor, factor, h, neg_mul]

end Pairs
end Riffle
