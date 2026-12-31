import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! One phase can start carrying very little weight. Can a bound on the
average miss a rise in that phase forever? The time index starts at a
strictly positive physical separation. A is the rescaled drop. -/
open MeasureTheory
noncomputable section
namespace Steady

theorem tilt (z q : ℝ) :
    (1-z)*z^2 - 2*q*((1-z)*z) + q^2*(1-z) = (1-z)*(z-q)^2 := by ring

theorem carry (a : ℕ → ℝ) (conv : ∀ m, 2*a (m+1) ≤ a m+a (m+2)) (n k : ℕ) :
    a n + k*(a (n+1)-a n) ≤ a (n+k) ∧
    a (n+1)-a n ≤ a (n+k+1)-a (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc]
    constructor
    · linarith [ih.1, ih.2]
    · linarith [conv (n+k), ih.2]

variable {X : Type*}
def rise (A : ℕ → X → ℝ) (n : ℕ) (x : X) := max (A (n+1) x - A n x) 0

theorem budget (A : ℕ → X → ℝ) (pos : ∀ m x, 0 ≤ A m x)
    (conv : ∀ m x, 2*A (m+1) x ≤ A m x + A (m+2) x) (n k : ℕ) (x : X) :
    (k:ℝ)*rise A n x ≤ A (n+k) x := by
  have h := (carry (fun j => A j x) (fun j => conv j x) n k).1
  unfold rise
  rcases le_total (A (n+1) x - A n x) 0 with l|l
  · rw [max_eq_right l, mul_zero]; exact pos _ _
  · rw [max_eq_left l]; exact (le_add_of_nonneg_left (pos n x)).trans h

/-- Good specifies which functions may be averaged, for example continuous
functions on a compact space. No uniform lower bound on phase weights. -/
theorem phases (A : ℕ → X → ℝ) (pos : ∀ m x, 0 ≤ A m x)
    (conv : ∀ m x, 2*A (m+1) x ≤ A m x + A (m+2) x)
    (Good : (X → ℝ) → Prop) (avg : (X → ℝ) → ℝ)
    (ok : ∀ n, Good (A n)) (up : ∀ n, Good (rise A n))
    (scale : ∀ (f : X → ℝ) (k : ℕ), Good f →
      Good (fun x => (k:ℝ)*f x) ∧ avg (fun x => (k:ℝ)*f x) = k * avg f)
    (mono : ∀ f g, Good f → Good g → (∀ x, f x ≤ g x) → avg f ≤ avg g)
    (strict : ∀ f, Good f → (∀ x, 0 ≤ f x) → ∀ x, 0 < f x → 0 < avg f) :
    (∃ B, ∀ N : ℕ, ∃ m ≥ N, avg (A m) ≤ B) ↔
      ∀ n x, A (n+1) x ≤ A n x := by
  constructor
  · rintro ⟨B, hB⟩ n x
    by_contra! h
    have p := strict _ (up n) (fun y => le_max_right _ _) x
      (lt_max_of_lt_left (sub_pos.mpr h))
    obtain ⟨K,hK⟩ := exists_nat_gt (B / avg (rise A n))
    obtain ⟨m,hm,hi⟩ := hB (n+K)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ m by omega)
    obtain ⟨g,hg⟩ := scale _ k (up n)
    have b := (mono _ _ g (ok (n+k)) (budget A pos conv n k)).trans hi
    rw [hg] at b
    have kp : (K:ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
    exact (not_lt_of_ge b) ((div_lt_iff₀ p).mp (hK.trans_le kp))
  · intro h
    refine ⟨avg (A 0),fun n => ⟨n,le_rfl,mono _ _ (ok n) (ok 0) ?_⟩⟩
    intro x
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (h n x).trans ih

open MeasureTheory.Measure
theorem integral_phases [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
    (A : ℕ → X → ℝ) (cont : ∀ n, Continuous (A n))
    (pos : ∀ m x, 0 ≤ A m x) (conv : ∀ m x, 2*A (m+1) x ≤ A m x + A (m+2) x) :
    (∃ B, ∀ N : ℕ, ∃ m ≥ N, (∫ x, A m x ∂μ) ≤ B) ↔ ∀ n x, A (n+1) x ≤ A n x := by
  have valid (f : X → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  apply phases A pos conv Continuous (fun f => ∫ x, f x ∂μ) cont
  · intro n
    exact ((cont (n+1)).sub (cont n)).max continuous_const
  · intro f k hf
    exact ⟨continuous_const.mul hf, integral_const_mul _ _⟩
  · intro f g hf hg h
    exact integral_mono (valid f hf) (valid g hg) h
  · intro f hf hp x hx
    exact integral_pos_of_integrable_nonneg_ne_zero hf (valid f hf) hp hx.ne'

#print axioms tilt
#print axioms carry
#print axioms budget
#print axioms phases
#print axioms integral_phases
end Steady
