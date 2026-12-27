import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A finite selection argument for smooth translated tests.
The interval grows with the derivative index. At the maximizing
index there is room left for every derivative in the Taylor remainder. -/
open Set Finset
noncomputable section
namespace TraceWindow

variable {E : Type*} [NormedAddCommGroup E]

def Window (R : ℝ) (j : ℕ) := Icc (-(j:ℝ)*R) ((j:ℝ)*R)

def Selected (F : ℕ → ℝ → E) (B R : ℝ) (m j : ℕ) (a : ℝ) : Prop :=
  a ∈ Window R j ∧ ‖F 0 0‖ * B^j ≤ ‖F j a‖ ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ m → ∀ t : ℝ, |t| ≤ R →
      ‖F (j+i) (a+t)‖ ≤ ‖F j a‖ * B^i

theorem select_row (F : ℕ → ℝ → E) (J m : ℕ) {B R : ℝ}
    (hB : 0 < B) (hR : 0 ≤ R) (cont : ∀ j, Continuous (F j))
    (tail : ∀ j : ℕ, J < j → j ≤ J+m → ∀ a ∈ Window R j,
      ‖F j a‖ < ‖F 0 0‖ * B^j) :
    ∃ j ≤ J, ∃ a, Selected F B R m j a := by
  let cost (j : ℕ) (s : ℝ) := ‖F j s‖ / B^j
  have zero (j : ℕ) : (0:ℝ) ∈ Window R j := by
    have u : 0 ≤ (j:ℝ)*R := by positivity
    exact ⟨by rw [neg_mul];linarith,u⟩
  have mx (j : ℕ) : ∃ s ∈ Window R j, IsMaxOn (cost j) (Window R j) s :=
    isCompact_Icc.exists_isMaxOn ⟨0,zero j⟩ ((cont j).norm.div_const _).continuousOn
  choose x hx high using mx
  obtain ⟨j,hj,opt⟩ := (range (J+m+1)).exists_max_image (fun i => cost i (x i))
    ⟨0,mem_range.mpr (by omega)⟩
  have best (i : ℕ) (hi : i ≤ J+m) (s : ℝ) (hs : s ∈ Window R i) :
      cost i s ≤ cost j (x j) := (high i hs).trans (opt i (mem_range.mpr (by omega)))
  have base := best 0 (by omega) 0 (zero 0)
  simp only [cost,pow_zero,div_one] at base
  have low := (le_div_iff₀ (pow_pos hB _)).mp base
  rw [Finset.mem_range] at hj
  have small : j ≤ J := by
    by_contra! h
    exact (tail j h (by omega) _ (hx j)).not_ge low
  refine ⟨j,small,x j,hx j,low,?_⟩
  intro i hi im t ht
  have hstep : R ≤ (i:ℝ)*R :=
    le_mul_of_one_le_left hR (by exact_mod_cast hi)
  have room : x j + t ∈ Window R (j+i) := by
    obtain ⟨a,b⟩ := hx j
    obtain ⟨c,d⟩ := abs_le.mp ht
    unfold Window
    rw [Set.mem_Icc,Nat.cast_add]
    constructor <;> linarith
  have q := best (j+i) (by omega) _ room
  simp only [cost,pow_add] at q
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at q
  apply le_of_mul_le_mul_right _ (pow_pos hB j)
  linarith

theorem tail_from_cap {F : ℕ → ℝ → E} {J m : ℕ} {B R C : ℝ}
    (hB : 1 ≤ B) (h : C < ‖F 0 0‖ * B^(J+1))
    (bound : ∀ j : ℕ, j ≤ J+m → ∀ a ∈ Window R j, ‖F j a‖ ≤ C) :
    ∀ j : ℕ, J < j → j ≤ J+m → ∀ a ∈ Window R j, ‖F j a‖ < ‖F 0 0‖ * B^j := by
  intro j hj htop a ha
  have hpow := pow_le_pow_right₀ hB (show J+1 ≤ j from hj)
  exact (bound j htop a ha).trans_lt (h.trans_le (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)))

#print axioms select_row
#print axioms tail_from_cap
end TraceWindow
