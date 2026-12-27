import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Card

/-! A finite comparison model. Edges 1,2,3 and 5,6,7 evaluate the
quadratic part. Edges 4 and 8 also carry the cubic coefficient. -/
namespace EightEdges

abbrev K := ZMod 11
structure Source where
  a : K
  b : K
  c : K
  d : K

def low (v : Source) (t : K) := v.a + v.b*t + v.c*t^2
def full (v : Source) (t : K) := low v t + v.d*t^3
abbrev Receipt := K × K × K × K × K × K
def keep (v : Source) : Receipt :=
  (low v 1,low v 2,low v 3,low v 5,low v 6,low v 7)
def fourth (v : Source) := full v 4
def eighth (v : Source) := full v 8
def hidden (d : K) : Source := ⟨0,0,0,d⟩

def predictLow (r : Receipt) := r.1 - 3*r.2.1 + 3*r.2.2.1
def readEight (r : Receipt) (ticket : K) :=
  15*r.1 - 35*r.2.1 + 21*r.2.2.1 + 8*(ticket-predictLow r)

theorem low_survives (v : Source) : predictLow (keep v) = low v 4 := by
  unfold predictLow keep low
  dsimp
  ring

theorem same (x y : K) : keep (hidden x) = keep (hidden y) := rfl
theorem lost : fourth (hidden 0) ≠ fourth (hidden 1) := by decide

theorem distinguish (x : K) : fourth (hidden x) = 9*x := by
  change 0+0*4+0*4^2+x*4^3 = _
  rw [show (4:K)^3=9 by decide]
  ring

theorem read_d (v : Source) : 5*(fourth v - predictLow (keep v)) = v.d := by
  rw [low_survives,fourth,full]
  have h : (5:K)*4^3=1 := by decide
  calc
    _ = (5*4^3)*v.d := by ring
    _ = _ := by rw [h,one_mul]

theorem fourth_repairs (v : Source) : readEight (keep v) (fourth v) = eighth v := by
  unfold readEight
  rw [low_survives]
  simp only [keep,fourth,eighth,full,low]
  ring

theorem exact_alphabet {A : Type} [Fintype A] (s : Source → A)
    (decode : Receipt → A → K) (ok : ∀ v, decode (keep v) (s v) = fourth v) :
    11 ≤ Fintype.card A := by
  have inj : Function.Injective (s ∘ hidden) := by
    intro x y eq
    have h := congrArg (decode (keep (hidden x))) eq
    change decode (keep (hidden x)) (s (hidden x)) =
        decode (keep (hidden y)) (s (hidden y)) at h
    rw [ok,ok,distinguish,distinguish] at h
    have h' := congrArg (fun u : K => 5*u) h
    change (5:K)*(9*x) = 5*(9*y) at h'
    rwa [← mul_assoc,← mul_assoc,show (5:K)*9=1 by decide,one_mul,one_mul] at h'
  simpa [K] using Fintype.card_le_of_injective _ inj

theorem no_bit (s : Source → Bool) (decode : Receipt → Bool → K) :
    ¬ ∀ v, decode (keep v) (s v) = fourth v := by
  intro h
  have a := exact_alphabet s decode h
  simp at a

#print axioms low_survives
#print axioms same
#print axioms lost
#print axioms distinguish
#print axioms read_d
#print axioms fourth_repairs
#print axioms exact_alphabet
#print axioms no_bit
end EightEdges
