import Mathlib

/-! CLEF v1.0 equation (52). The index n is the final index, starting at zero.
    The lag p is a natural number. Use only 1 ≤ p ≤ n. A denominator of zero
    is out of scope, even though Lean gives division on a field a total value. -/
noncomputable section
namespace Review18.Cadence
open Finset

def pairs (n p : ℕ) : Finset ℕ := (range (n+1)).filter fun i => i+p ≤ n
theorem starts (n p : ℕ) : pairs n p = range (n+1-p) := by
  ext i
  simp only [pairs, mem_filter, mem_range]
  omega

theorem count (n p : ℕ) (hp : p ≤ n) :
    (pairs n p).card = n-p+1 := by
  rw [starts,card_range]
  omega

def total (s : ℕ → ℚ) (n p : ℕ) :=
  ∑ i ∈ range (n-p+1), |s i - s (i+p)|

def printed (s : ℕ → ℚ) (n p : ℕ) := total s n p / ((n-p : ℕ) : ℚ)
def mean (s : ℕ → ℚ) (n p : ℕ) := total s n p / ((n-p+1 : ℕ) : ℚ)

theorem distortion (s : ℕ → ℚ) (n p : ℕ) (hp : p < n) :
    printed s n p = mean s n p * (((n-p+1 : ℕ) : ℚ) / ((n-p : ℕ) : ℚ)) := by
  have h : 0 < n-p := by omega
  have h1 : ((n-p : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : ((n-p+1 : ℕ) : ℚ) ≠ 0 := by positivity
  unfold printed mean
  field_simp

theorem terminal_pair (s : ℕ → ℚ) (n : ℕ) :
    mean s n n = |s 0 - s n| := by simp [mean,total]

def readings (i : ℕ) : ℚ := if i = 1 then 1/5 else if i = 3 then 1 else 0
def score (d : ℚ) := 1 - min 1 (max 0 d)

theorem two_averages :
    printed readings 3 1 = 7/10 ∧ printed readings 3 2 = 4/5 ∧
    mean readings 3 1 = 7/15 ∧ mean readings 3 2 = 2/5 := by
  norm_num [printed, mean, total, sum_range_succ, readings]

theorem lag_reversal :
    score (printed readings 3 1) > score (printed readings 3 2) ∧
    score (mean readings 3 1) < score (mean readings 3 2) := by
  obtain ⟨a,b,c,d⟩ := two_averages
  rw [a,b,c,d]
  norm_num [score,min_def,max_def]

#print axioms starts
#print axioms count
#print axioms distortion
#print axioms terminal_pair
#print axioms two_averages
#print axioms lag_reversal
end Review18.Cadence
