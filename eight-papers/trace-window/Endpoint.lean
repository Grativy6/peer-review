import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The real one-word endpoint. Rounding is down. If the true
coefficient differs by at most 1/Q, a hidden word m<Q costs at
most one unit of rounding. An exact block count tests larger errors. -/
namespace TraceWindow

theorem grid_tolerance {Q w x : ℝ} (hq : 0 < Q) (hw : 0 < w)
    (h : x ≤ 1/Q) : x*(w*Q) ≤ w := by
  have a := (le_div_iff₀ hq).mp h
  linarith [mul_le_mul_of_nonneg_left a hw.le]

theorem rounding {Q m δ z : ℝ} (q : 0 < Q) (a : 0 ≤ m) (b : m ≤ Q)
    (err : |δ| ≤ 1/Q) : |⌊z+δ*m⌋-⌊z⌋| ≤ (1:ℤ) := by
  have h : |δ*m| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg a]
    exact (mul_le_mul_of_nonneg_left b (abs_nonneg δ)).trans ((le_div_iff₀ q).mp err)
  have h1 : ⌊z+δ*m⌋ ≤ ⌊z+1⌋ := Int.floor_mono (by linarith [abs_le.mp h])
  have h2 : ⌊z⌋ ≤ ⌊z+δ*m+1⌋ := Int.floor_mono (by linarith [abs_le.mp h])
  rw [Int.floor_add_one] at h1 h2
  rw [abs_le]
  omega

theorem block_shift (m D : ℕ) :
    ⌊(m:ℝ) + (m:ℝ)/D⌋ - (m:ℤ) = ((m/D:ℕ):ℤ) := by
  rw [Int.floor_natCast_add,Int.floor_div_natCast,Int.floor_natCast,Int.natCast_ediv]
  omega

theorem block_fiber {D H i : ℕ} (d : 0 < D) (hi : i < H) :
    (Finset.range (H*D)).filter (fun m => m / D = i) =
      Finset.Ico (i*D) ((i+1)*D) := by
  ext m
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
  rw [← Nat.le_div_iff_mul_le d,← Nat.div_lt_iff_lt_mul d,← Nat.div_lt_iff_lt_mul d]
  omega

theorem block_count {D H i : ℕ} (d : 0 < D) (hi : i < H) :
    ((Finset.range (H*D)).filter (fun m => m / D = i)).card = D := by
  rw [block_fiber d hi,Nat.card_Ico,Nat.succ_mul]
  omega

#print axioms grid_tolerance
#print axioms rounding
#print axioms block_shift
#print axioms block_count
end TraceWindow
