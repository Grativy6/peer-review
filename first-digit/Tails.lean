import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The signed tail of the 1938 correction, with integer header fixed.
Index 0 is the first signed digit; its absolute weight is 2/3.
All prefix guarantees refer to an unknown residual in [-2,2]. -/
noncomputable section
open Filter Topology
namespace Tail

def scale (n : ℕ) : ℝ := (2/3:ℝ)^n
def delta (i : ℕ) (bit : Bool) := if bit then scale (i+1) else -scale (i+1)

def center (w : ℕ → Bool) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, delta j (w j)
def walk (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => walk p n + delta n (decide (walk p n ≤ p n))
def write (p : ℕ → ℝ) (n : ℕ) := decide (walk p n ≤ p n)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem scale_step (n : ℕ) : scale (n+1) = scale n * (2/3) := by
  exact pow_succ _ _
theorem scale_down {i n : ℕ} (h : i ≤ n) : scale n ≤ scale i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem center_step (w : ℕ → Bool) (n : ℕ) :
    center w (n+1) = center w n + delta n (w n) := Finset.sum_range_succ _ _

theorem move_bound (n : ℕ) (x c y : ℝ)
    (old : |x-c| ≤ 2*scale n) (sample : |x-y| ≤ scale (n+1)) :
    |x-(c+delta n (decide (c ≤ y)))| ≤ 2*scale (n+1) := by
  obtain ⟨lo,hi⟩ := abs_le.mp old
  obtain ⟨lo',hi'⟩ := abs_le.mp sample
  simp only [delta,decide_eq_true_eq]
  split <;> apply abs_le.mpr <;> constructor <;> linarith [scale_step n]

theorem writes (p : ℕ → ℝ) (n : ℕ) : center (write p) n = walk p n := by
  induction n with
  | zero => simp [center,walk]
  | succ n ih => rw [center_step,ih,walk,write]

theorem prefix_bound (p : ℕ → ℝ) (x : ℝ) (h : |x| ≤ 2) (n : ℕ)
    (ok : ∀ i < n, |x-p i| ≤ scale (i+1)) :
    |x-center (write p) n| ≤ 2*scale n := by
  rw [writes]
  induction n with
  | zero => simpa [walk,scale] using h
  | succ n ih =>
    rw [walk]
    exact move_bound _ _ _ _ (ih fun i hi => ok i (by omega)) (ok n (by omega))

theorem exact_tail (p : ℕ → ℝ) (x : ℝ) (h : |x| ≤ 2)
    (ok : ∀ i, |x-p i| ≤ scale (i+1)) :
    Tendsto (center (write p)) atTop (𝓝 x) := by
  have hz : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lo := (tendsto_const_nhds (x:=x)).sub (hz.const_mul 2)
  have hi := (tendsto_const_nhds (x:=x)).add (hz.const_mul 2)
  simp only [mul_zero, sub_zero, add_zero] at lo hi
  apply lo.squeeze hi
  · intro n
    have b := (abs_le.mp (prefix_bound p x h n (fun i _ => ok i))).2
    dsimp; linarith
  · intro n
    have b := (abs_le.mp (prefix_bound p x h n (fun i _ => ok i))).1
    dsimp; linarith

/-- Every point in the signed tail interval has a name. -/
theorem expansion (x : ℝ) (h : |x| ≤ 2) :
    ∃ w, Tendsto (center w) atTop (𝓝 x) :=
  ⟨write (fun _ => x),exact_tail (fun _ => x) x h (fun n => by simp [(scale_pos _).le])⟩

/-- If a prefix is not at the far left, the very first possible gap
already costs twice the last weight. -/
theorem left_gap (w : ℕ → Bool) (n : ℕ) :
    center w n = -2+2*scale n ∨ -2+4*scale n ≤ center w n := by
  induction n with
  | zero => left; norm_num [center,scale]
  | succ n ih =>
    rw [center_step,delta]
    rcases ih with e|e
    · split
      · right;linarith [scale_step n]
      · left;linarith [scale_step n]
    · right; split <;> linarith [scale_step n,scale_pos n]

def Covers (w : ℕ → Bool) (n : ℕ) (l r : ℝ) : Prop :=
  |l-center w n| ≤ 2*scale n ∧ |r-center w n| ≤ 2*scale n

def Guarantee (n : ℕ) (width : ℝ) : Prop :=
  ∀ l r : ℝ, -2 ≤ l → l ≤ r → r ≤ 2 → r-l ≤ width → ∃ w, Covers w n l r

theorem block_iff (n : ℕ) (hn : 0 < n) (width : ℝ) :
    Guarantee n width ↔ width ≤ 2*scale n := by
  constructor
  · intro safe
    by_contra! large
    let d := min (scale n / 2) ((width-2*scale n)/4)
    have hd : 0 < d := lt_min (by linarith [scale_pos n]) (by linarith)
    have h1 : d ≤ scale n / 2 := min_le_left _ _
    have h2 : d ≤ (width-2*scale n)/4 := min_le_right _ _
    have h3 : scale n ≤ 2/3 := by
      simpa [scale] using scale_down (show 1 ≤ n by omega)
    obtain ⟨w,hl,hr⟩ := safe (-2+2*scale n-d) (-2+4*scale n+d)
      (by linarith) (by linarith) (by linarith) (by linarith)
    rcases left_gap w n with eq|gt
    · linarith [(abs_le.mp hr).2]
    · linarith [(abs_le.mp hl).1]
  · intro hw l r hl hlr hr small
    let p := fun _ : ℕ => (l+r)/2
    have bound (i : ℕ) (hi : i < n) : scale n ≤ scale (i+1) :=
      scale_down (by omega)
    refine ⟨write p,?_,?_⟩
    · apply prefix_bound p l (by rw [abs_le]; constructor <;> linarith)
      intro i hi
      unfold p
      rw [abs_le]; constructor <;> linarith [bound i hi]
    · apply prefix_bound p r (by rw [abs_le]; constructor <;> linarith)
      intro i hi
      unfold p
      rw [abs_le]; constructor <;> linarith [bound i hi]

end Tail
end

namespace Tail

/-- Executable version. All branch decisions are rational comparisons. -/
def rational (p : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => rational p n + if rational p n ≤ p n then (2/3:ℚ)^(n+1) else -(2/3:ℚ)^(n+1)

def bit (p : ℕ → ℚ) (n : ℕ) := decide (rational p n ≤ p n)

theorem rational_agrees (p : ℕ → ℚ) :
    bit p = write (fun i => (p i:ℝ)) := by
  have aux (n : ℕ) : (rational p n : ℝ) = walk (fun i => (p i:ℝ)) n := by
    induction n with
    | zero => simp [rational,walk]
    | succ n ih =>
      rw [rational,walk]
      simp [delta, ← ih, scale, apply_ite Rat.cast]
  funext n
  rw [bit,write, ← aux]
  simp

#print axioms move_bound
#print axioms prefix_bound
#print axioms exact_tail
#print axioms expansion
#print axioms left_gap
#print axioms block_iff
#print axioms rational_agrees
end Tail
