import Mathlib

/- A finite review of Bell (1964), §IV. The three common directions are 120°
   apart. Each deterministic local assignment gives one card of six signs.
   Correlations use one setting-independent law on the 64 cards. -/
namespace BellCards
noncomputable section

structure Card where
  a : Bool
  b : Bool
  c : Bool
  x : Bool
  y : Bool
  z : Bool
deriving DecidableEq, Fintype

open Card

def U : Card := ⟨true,true,true,true,true,true⟩
def V : Card := ⟨false,false,false,false,false,false⟩
def A : Card := ⟨true,false,false,false,true,true⟩
def B : Card := ⟨false,true,false,true,false,true⟩
def C : Card := ⟨false,false,true,true,true,false⟩
def D : Card := ⟨false,true,true,true,false,false⟩
def E : Card := ⟨true,false,true,false,true,false⟩
def F : Card := ⟨true,true,false,false,false,true⟩

def face : Finset Card := {U,V,A,B,C,D,E,F}
def s (v : Bool) : ℤ := if v then 1 else -1
def pair (i j : Card → Bool) (t : Card) : ℤ := s (i t) * s (j t)
def score (t : Card) : ℤ :=
  3 * (pair a y t + pair a z t + pair b x t + pair b z t + pair c x t + pair c y t)
    - 2 * (pair a x t + pair b y t + pair c z t)

set_option maxHeartbeats 1500000 in
theorem local_bound (t : Card) :
    (if t ∈ face then score t = 12 else score t ≤ 8) := by
  rcases t with ⟨i,j,k,l,m,n⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;> decide

abbrev Law := Card → ℝ
structure Valid (w : Law) : Prop where
  pos : ∀ t, 0 ≤ w t
  mass : ∑ t, w t = 1

def R (w : Law) (i j : Card → Bool) : ℝ := ∑ t, w t * (pair i j t : ℝ)
def mean (w : Law) (i : Card → Bool) : ℝ := ∑ t, w t * (s (i t) : ℝ)
def fair (w : Law) : Prop :=
  mean w a = 0 ∧ mean w b = 0 ∧ mean w c = 0 ∧
  mean w x = 0 ∧ mean w y = 0 ∧ mean w z = 0

def fits (w : Law) (e : ℝ) : Prop :=
  |R w a x + 1| ≤ e ∧ |R w b y + 1| ≤ e ∧ |R w c z + 1| ≤ e ∧
  |R w a y - 1/2| ≤ e ∧ |R w a z - 1/2| ≤ e ∧ |R w b x - 1/2| ≤ e ∧
  |R w b z - 1/2| ≤ e ∧ |R w c x - 1/2| ≤ e ∧ |R w c y - 1/2| ≤ e

def outside (w : Law) : ℝ := ∑ t, if t ∈ face then 0 else w t

variable {w : Law} {e : ℝ}

theorem nonneg (h : Valid w) : 0 ≤ outside w := by
  unfold outside
  exact Finset.sum_nonneg fun t _ => by split <;> simp [h.pos]

theorem sum_bound (h : Valid w) :
    3*(R w a y + R w a z + R w b x + R w b z + R w c x + R w c y) -
    2*(R w a x + R w b y + R w c z) + 4 * outside w ≤ 12 := by
  calc
    _ = ∑ t, (w t * (score t : ℝ) + 4 * (if t ∈ face then 0 else w t)) := by
      simp only [R, outside, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold score
      push_cast
      ring
    _ ≤ ∑ t, w t * 12 := by
      refine Finset.sum_le_sum fun t _ => ?_
      have ht := local_bound t
      split <;> rename_i hn
      · simp only [hn, ↓reduceIte] at ht
        simp [ht]
      · simp only [hn, ↓reduceIte] at ht
        have ht' : (score t : ℝ) ≤ 8 := by exact_mod_cast ht
        nlinarith [h.pos t]
    _ = 12 := by rw [← Finset.sum_mul, h.mass, one_mul]

/-- At error 1/8 + η, at most 6η of the law can be outside the eight cards. -/
theorem stability (h : Valid w) (ok : fits w e) : outside w ≤ 6 * (e - 1/8) := by
  unfold fits at ok
  simp only [abs_le] at ok
  linarith [sum_bound h]

theorem lower (h : Valid w) (ok : fits w e) : 1/8 ≤ e := by
  linarith [stability h ok, nonneg h]

theorem support (h : Valid w) (ok : fits w (1/8)) (t : Card) (ht : t ∉ face) :
    w t = 0 := by
  have hz : outside w = 0 := by linarith [stability h ok, nonneg h]
  unfold outside at hz
  have hl := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (f := fun t => if t ∈ face then (0:ℝ) else w t)
    (fun i _ => by split <;> simp [h.pos])).mp hz t (Finset.mem_univ _)
  simpa [ht] using hl

end
end BellCards
