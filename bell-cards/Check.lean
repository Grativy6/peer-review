import Counts
import Page199

namespace BellCards
noncomputable section
open Card

/-- Nine product means in row-major order and Alice's three means. -/
def receipt (w : Law) : List ℝ :=
  [R w a x, R w a y, R w a z, R w b x, R w b y, R w b z,
   R w c x, R w c y, R w c z, mean w a, mean w b, mean w c]

theorem common {n : ℕ} {w : Law} {k : Card → ℕ} (h : Pack n w k) :
    receipt w = [-7/8,3/8,3/8,3/8,-7/8,3/8,3/8,3/8,-7/8,0,0,0] := by
  obtain ⟨aa,bb,cc,ab,ac,ba,bc,ca,cb⟩ := entries h.valid h.optimal
  obtain ⟨u,v,z0⟩ := h.balanced
  unfold receipt
  rw [aa,ab,ac,ba,bb,bc,ca,cb,cc,u,v,z0]

theorem no_reader :
    ¬ ∃ read : List ℝ → ℝ, ∀ (w : Law) (k : Card → ℕ),
      Pack 16 w k → read (receipt w) = plus 16 w := by
  rintro ⟨read, ok⟩
  obtain ⟨w, h, small⟩ := sufficient 1 0 (by decide) (by decide)
  obtain ⟨v, g, large⟩ := sufficient 1 1 (by decide) (by decide)
  have eq := (common h).trans (common g).symm
  have bad : plus 16 w = plus 16 v :=
    (ok w _ h).symm.trans ((congrArg read eq).trans (ok v _ g))
  norm_num at small large
  linarith

/-- With the size fixed at 16 the extra observation can be a single bit. -/
theorem one_bit {w w' : Law} {k k' : Card → ℕ} (h : Pack 16 w k) (g : Pack 16 w' k')
    (same : plus 16 w > 8 ↔ plus 16 w' > 8) : w = w' := by
  obtain ⟨r, er, hr, ur⟩ := necessary h
  obtain ⟨s', es, hs, us⟩ := necessary g
  have er' : r = 1 := by omega
  have es' : s' = 1 := by omega
  subst r s'
  have peq : plus 16 w = plus 16 w' := by
    have a0 : k U = 0 ∨ k U = 1 := by omega
    have b0 : k' U = 0 ∨ k' U = 1 := by omega
    rcases a0 with a0|a0 <;> rcases b0 with b0|b0 <;>
      norm_num [a0,b0] at ur us <;> rw [ur, us] at same ⊢ <;> norm_num at *
  apply read_one h.valid g.valid h.optimal g.optimal h.balanced g.balanced
  unfold plus at peq
  norm_num at peq
  linarith

#print axioms BellReview.four
#print axioms BellReview.eq22
#print axioms BellReview.ceiling
#print axioms BellReview.at_sixty
#print axioms BellReview.four_angles
#print axioms BellCards.stability
#print axioms BellCards.lower
#print axioms BellCards.support
#print axioms BellCards.entries
#print axioms BellCards.pairs
#print axioms BellCards.unique_fair
#print axioms BellCards.deck_ok
#print axioms BellCards.tilted_ok
#print axioms BellCards.deck_size
#print axioms BellCards.construct
#print axioms BellCards.reconstruct
#print axioms BellCards.read_one
#print axioms BellCards.necessary
#print axioms BellCards.sufficient
#print axioms BellCards.no_reader
#print axioms BellCards.one_bit
end
end BellCards
