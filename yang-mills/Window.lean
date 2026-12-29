import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The Tenth Room, from Chat-Hearthline via Chris Pang.
For each finite-support vector, d and e are its diagonal and doubled real
edge contributions, m its squared room norms. This proves the sharp window
bound using only real scalings of that vector, for every positive length.
There is no finite bound on the number or dimension of the rooms here. -/
namespace Windows
noncomputable section
open Finset Real

def W (L : ℕ) : Finset ℤ := Icc 1 (L:ℤ)
def theta (L : ℕ) : ℝ := π / ((L:ℝ)+1)
def cutoff (L : ℕ) : ℝ := (1+cos (theta L))/2
def weight (L : ℕ) (j : ℤ) : ℝ :=
  if j ∈ W L then sin ((j:ℝ)*theta L) else 0

theorem support {L : ℕ} {j : ℤ} (h : weight L j ≠ 0) : j ∈ W L := by
  by_contra hn
  simp [weight, hn] at h

theorem value {L : ℕ} {j : ℤ} (lo : 0 ≤ j) (hi : j ≤ (L:ℤ)+1) :
    weight L j = sin ((j:ℝ)*theta L) := by
  by_cases h : j ∈ W L
  · simp [weight,h]
  simp only [weight, if_neg h]
  simp only [W,mem_Icc] at h
  obtain h' | h' : j = 0 ∨ j = (L:ℤ)+1 := by omega
  · simp [h']
  · rw [h']
    push_cast
    have pos : 0 < (L:ℝ) + 1 := by positivity
    rw [theta,mul_div_cancel₀ _ pos.ne',sin_pi]

theorem recurrence {L : ℕ} {j : ℤ} (h : j ∈ W L) :
    weight L (j-1) + weight L (j+1) = 2*cos (theta L)*weight L j := by
  have hh := mem_Icc.mp h
  rw [value (j:=j-1) (by omega) (by omega),value (j:=j+1) (by omega) (by omega),
      value (j:=j) (by omega) (by omega)]
  push_cast
  rw [sub_mul,add_mul,one_mul,sin_sub,sin_add]
  ring

def total (L : ℕ) : ℝ := ∑ j ∈ W L, weight L j ^ 2

theorem mass_pos (L : ℕ) (h : 0 < L) : 0 < total L := by
  have ht : theta L < π := by
    rw [theta, div_lt_iff₀ (by positivity : 0 < (L:ℝ)+1)]
    have pos : 0 < π*(L:ℝ) := by positivity
    linarith
  have one : (1:ℤ) ∈ W L := by rw [W,mem_Icc]; omega
  apply sum_pos' (fun i _ => sq_nonneg _)
  refine ⟨1,one,?_⟩
  simp only [weight, if_pos one, Int.cast_one, one_mul]
  have hh := sin_pos_of_pos_of_lt_pi (show 0 < theta L by unfold theta; positivity) ht
  exact pow_pos hh 2

theorem overlap (L : ℕ) :
    ∑ j ∈ W L, weight L j * weight L (j+1) = cos (theta L) * total L := by
  have prev : ∑ j ∈ W L, weight L j * weight L (j-1) =
      ∑ j ∈ W L, weight L j * weight L (j+1) := by
    apply sum_bij_ne_zero (fun j _ _ => j-1)
    · intro j _ hj
      exact support (right_ne_zero_of_mul hj)
    · intro i _ _ j _ _ eq
      omega
    · intro j hj hn
      refine ⟨j+1,support (right_ne_zero_of_mul hn),?_,by omega⟩
      rw [show j + 1 - 1 = j by omega, mul_comm]
      exact hn
    · intro j _ _
      rw [sub_add_cancel,mul_comm]
  have rel : ∑ j ∈ W L, (weight L j * weight L (j-1) + weight L j * weight L (j+1)) =
      2*cos (theta L)*total L := by
    unfold total
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [← mul_add,recurrence hj]
    ring
  rw [sum_add_distrib,prev] at rel
  linarith only [rel]

def shifts (I : Finset ℤ) (L : ℕ) : Finset ℤ :=
  I.biUnion fun i => (W L).image (fun j => i-j)

theorem slide {I : Finset ℤ} {L : ℕ} (f : ℤ → ℝ)
    (hf : ∀ j, f j ≠ 0 → j ∈ W L) {i : ℤ} (hi : i ∈ I) :
    ∑ t ∈ shifts I L, f (i-t) = ∑ j ∈ W L, f j := by
  apply sum_bij_ne_zero (fun t _ _ => i-t)
  · intro t _ ht
    exact hf _ ht
  · intro u _ _ v _ _ eq
    omega
  · intro j hj hn
    refine ⟨i-j,mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨j,hj,rfl⟩⟩,?_,by omega⟩
    rwa [sub_sub_cancel]
  · intro t _ _
    rfl

/-- The window assumption is needed only on the translated sine masks.
    The sign-flipped input gives the second hypothesis by positivity. -/
theorem bound (I : Finset ℤ) (L : ℕ) (hL : 0 < L)
    (d e m : ℤ → ℝ) (b : ℝ)
    (windows : ∀ t : ℤ, (∑ i ∈ I, (d i * weight L (i-t)^2 +
      e i * (weight L (i-t)*weight L (i+1-t)))) ≤ b * ∑ i ∈ I, m i * weight L (i-t)^2)
    (flip : 0 ≤ ∑ i ∈ I, (d i - e i)) :
    cutoff L * (∑ i ∈ I, (d i + e i)) ≤ b * ∑ i ∈ I, m i := by
  have diag (f : ℤ → ℝ) : (∑ t ∈ shifts I L, ∑ i ∈ I, f i * weight L (i-t)^2) =
      (∑ i ∈ I, f i)*total L := by
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [← mul_sum]
    congr 1
    exact slide (fun j => weight L j^2) (fun _ hn => support (fun h => hn (by simp [h]))) hi
  have edge : (∑ t ∈ shifts I L, ∑ i ∈ I, e i * (weight L (i-t)*weight L (i+1-t))) =
      (∑ i ∈ I, e i)*(cos (theta L)*total L) := by
    rw [sum_comm,sum_mul,← overlap]
    apply sum_congr rfl
    intro i hi
    rw [← mul_sum]
    congr 1
    simp_rw [show ∀ t : ℤ, i+1-t=i-t+1 from fun _ => by omega]
    exact slide (fun j => weight L j * weight L (j+1))
      (fun _ h => support (left_ne_zero_of_mul h)) hi
  have result := sum_le_sum (s:=shifts I L) (fun t _ => windows t)
  simp only [sum_add_distrib] at result
  rw [diag,edge,← mul_sum,diag] at result
  have main : (∑ i ∈ I, d i) + cos (theta L)*(∑ i ∈ I, e i) ≤ b*(∑ i ∈ I, m i) := by
    apply le_of_mul_le_mul_right _ (mass_pos L hL)
    linarith only [result]
  rw [sum_sub_distrib] at flip
  have other := mul_nonneg (sub_nonneg.mpr (cos_le_one (theta L))) flip
  rw [cutoff,sum_add_distrib]
  linarith only [main,other]

#print axioms recurrence
#print axioms mass_pos
#print axioms overlap
#print axioms slide
#print axioms bound
end
end Windows

