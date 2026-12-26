import SharpDistance
import PoolBound
import Visibility
import WidthThree

open GridCheck Finset

-- The hypotheses on graph geometry and on decimal rounding are
-- explained in the review. This file consumes the resulting models.
example : Nat.card {p : WidthThree.PathCode // WidthThree.Legal p} = 16777216 :=
  WidthThree.size

example (w : Word) :
    ((WidthThree.retained (WidthThree.encode w) true).card:ℤ) +
    ((WidthThree.retained (WidthThree.encode w) false).card:ℤ) = 74 := by
  obtain ⟨a,b⟩ := WidthThree.observations w
  omega

example (j : ℕ) (h : j≤4) : moment four j = moment uniform j :=
  same_statistics j h

example (p : Word → ℝ) (h : Pass p) (s : Finset Word) :
    deviation p s ≤ deviation four chosen := by
  rw [sharp.2.2.2]
  exact maximum h s

example (u v : Batch) (a : Fits panelA u) (b : Fits panelB (Pool.flip v)) :
    6 ≤ (univ.image u).card ∧ 7 ≤ (univ.image u ∪ univ.image v).card :=
  ⟨six_required (.inl rfl) a,Pool.seven_required a b⟩

example :
    ∃ u v : Batch, Fits panelA u ∧ Fits panelB (Pool.flip v) ∧
      (univ.image u ∪ univ.image v).card=7 :=
  ⟨_,_,Pool.seven_attained⟩

example : Visibility.biased ≠ uniform := by
  intro h
  have a := Visibility.lost.1
  rw [h,uniform] at a
  norm_num [N] at a

#print axioms GridCheck.WidthThree.size
#print axioms GridCheck.WidthThree.observations
#print axioms GridCheck.fair
#print axioms GridCheck.same_statistics
#print axioms GridCheck.support_min
#print axioms GridCheck.sharp
#print axioms GridCheck.maximum
#print axioms GridCheck.six_required
#print axioms GridCheck.six_attained
#print axioms GridCheck.Pool.seven_required
#print axioms GridCheck.Pool.seven_attained
#print axioms GridCheck.Visibility.nonneg
#print axioms GridCheck.Visibility.normalized
#print axioms GridCheck.Visibility.face
#print axioms GridCheck.Visibility.histogram
#print axioms GridCheck.Visibility.lost
#print axioms GridCheck.Visibility.recover
