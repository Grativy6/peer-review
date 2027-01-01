import Nodes
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

namespace Tilt
open Nodes

/-- Each calibrated tilted reading at frequency m+1 has one extra
    horizontal factor b. Recover signed heights over the complex field
    or any commutative domain, given the coefficient formulas. -/
theorem signed {K : Type*} [CommRing K] [NoZeroDivisors K]
    (bs : List K) (w h k : K → K) (gain : ℕ → K)
    (distinct : bs.Nodup) (hw : ∀ b ∈ bs, w b ≠ 0)
    (hb : ∀ b ∈ bs, b ≠ 0) (hg : ∀ m < bs.length, gain m ≠ 0)
    (observed : ∀ m < bs.length,
      gain m * moment (fun b => w b * b * h b) m bs =
      gain m * moment (fun b => w b * b * k b) m bs) :
    ∀ b ∈ bs, h b = k b := by
  apply band bs (fun b => w b * b) h k (fun _ => 0) gain distinct _ hg
  · intro m hm
    exact congrArg (fun u => 0 - u) (observed m hm)
  · exact fun b hmem => mul_ne_zero (hw b hmem) (hb b hmem)

-- D is a vector of weighted inverse squared distances.
-- Any displacement can be made by two feasible skies.
theorem interiors {ι : Type*} (floor v : ι → ℝ) :
    ∃ x y : ι → ℝ, (∀ i, floor i < x i ∧ floor i < y i) ∧
      ∀ i, x i - y i = v i := by
  refine ⟨fun i => floor i + (v i)^2 + 1 + v i, fun i => floor i + (v i)^2 + 1, ?_, ?_⟩
  · intro i
    constructor <;> linarith [sq_nonneg (v i), sq_nonneg (v i + 1/2)]
  · intro i
    ring

/-- Responses and the question act on differences. This form keeps
    the obstruction constructive, without any choice of coordinates. -/
theorem readable {ι : Type*} (floor : ι → ℝ) (silent unchanged : (ι → ℝ) → Prop) :
    (∀ x y : ι → ℝ, (∀ i, floor i < x i ∧ floor i < y i) →
      silent (fun i => x i - y i) → unchanged (fun i => x i - y i)) ↔
    (∀ v, silent v → unchanged v) := by
  constructor
  · intro test v hv
    obtain ⟨x,y,hf,he⟩ := interiors floor v
    have heq : (fun i => x i - y i) = v := funext he
    rw [← heq] at hv ⊢
    exact test x y hf hv
  · exact fun test x y _ => test _

end Tilt
#print axioms Tilt.signed
#print axioms Tilt.interiors
#print axioms Tilt.readable
