import Tails
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-! Endpoint-to-digit rule. A report n gives rational endpoints.
Take the floor of the first midpoint as the integer header. Each
following digit needs only rational operations and finite input. -/
namespace Tail
open Filter Topology

structure Input where
  lower : ℕ → ℚ
  upper : ℕ → ℚ

def mid (p : Input) (n : ℕ) := (p.lower n + p.upper n)/2
def header (p : Input) : ℤ := ⌊mid p 1⌋
def residual (p : Input) (i : ℕ) : ℚ := mid p (i+1) - (header p : ℚ)

def Brackets (p : Input) (x : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    (p.lower n : ℝ) ≤ x ∧ x ≤ (p.upper n : ℝ) ∧
    (p.upper n : ℝ) - (p.lower n : ℝ) < (1/2:ℝ)^n

theorem midbound {p : Input} {x : ℝ} (h : Brackets p x) (n : ℕ) (hn : 0 < n) :
    |x - (mid p n : ℝ)| < (1/2:ℝ)^n / 2 := by
  obtain ⟨lo,hi,small⟩ := h n hn
  unfold mid
  push_cast
  rw [abs_lt]; constructor <;> linarith

theorem safe_header {p : Input} {x : ℝ} (h : Brackets p x) :
    |x-(header p : ℝ)| ≤ 2 := by
  have small := abs_lt.mp (midbound h 1 (by decide))
  have lo : (header p : ℝ) ≤ (mid p 1 : ℝ) := by
    exact_mod_cast (Int.floor_le (mid p 1))
  have hi : (mid p 1 : ℝ) < (header p : ℝ) + 1 := by
    exact_mod_cast (Int.lt_floor_add_one (mid p 1))
  rw [abs_le]; constructor <;> linarith

theorem samples {p : Input} {x : ℝ} (h : Brackets p x) (i : ℕ) :
    |x-(header p : ℝ) - (residual p i : ℝ)| ≤ scale (i+1) := by
  have s := midbound h (i+1) (by omega)
  have le : (1/2:ℝ)^(i+1) ≤ scale (i+1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  unfold residual
  push_cast
  rw [sub_sub_sub_cancel_right]
  linarith [scale_pos (i+1)]

theorem uniform_stream {p : Input} {x : ℝ} (h : Brackets p x) :
    Tendsto (fun n => (header p : ℝ) + center (bit (residual p)) n) atTop (𝓝 x) := by
  rw [rational_agrees]
  have q := (exact_tail (fun i => (residual p i : ℝ)) _ (safe_header h)
    (samples h)).const_add (header p : ℝ)
  simpa using q

theorem range_after (w : ℕ → Bool) (k n : ℕ) (hn : k ≤ n) :
    |center w n-center w k| ≤ 2*scale k - 2*scale n := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [center_step,delta]
    have a := abs_le.mp ih
    split <;> rw [abs_le] <;> constructor <;> linarith [scale_step n, scale_pos n]

theorem necessary {w : ℕ → Bool} {x : ℝ}
    (h : Tendsto (center w) atTop (𝓝 x)) (k : ℕ) :
    |x-center w k| ≤ 2*scale k := by
  apply le_of_tendsto (h.sub_const (center w k)).abs
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (range_after w k n hn).trans (by linarith [scale_pos n])

/-- An uncertainty of width 2^(-101) buys exactly 174 tail signs
in the worst case, with the integer header held fixed. -/
theorem hundred :
    Guarantee 174 ((1/2 : ℝ)^101) ∧ ¬ Guarantee 175 ((1/2 : ℝ)^101) := by
  rw [block_iff 174 (by decide),block_iff 175 (by decide)]
  norm_num [scale]

/-- The two continuations on either side of the original midpoint
can still be inside every one of an arbitrarily long initial run. -/
theorem unsettled (n : ℕ) :
    ∃ x y : ℚ, x < 1/2 ∧ 1/2 < y ∧ ∀ i ≤ n,
    1/2-(1/2 : ℚ)^i/4 < x ∧ y < 1/2+(1/2 : ℚ)^i/4 := by
  let t := (1/2 : ℚ)^n
  have ht : 0 < t := by unfold t; positivity
  refine ⟨1/2-t/16,1/2+t/16,by linarith,by linarith,?_⟩
  intro i hi
  have h : t ≤ (1/2:ℚ)^i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
  constructor <;> linarith

#print axioms midbound
#print axioms safe_header
#print axioms samples
#print axioms uniform_stream
#print axioms range_after
#print axioms necessary
#print axioms hundred
#print axioms unsettled
end Tail
