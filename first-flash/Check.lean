import Boundary
import Paper

open FirstFlash.Path

/-- At the example's observed magnitudes both answers occur. -/
example : ∃ p u : FirstFlash.Path, p.Fits 4 5 25 ∧ u.Fits 4 5 25 ∧ p.hit ∧ ¬u.hit :=
  (ambiguity 4 5 25 (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Exactly at the other endpoint an isolated flash always reaches threshold. -/
example (p : FirstFlash.Path) (h : p.Fits 4 5 32) : p.hit :=
  (read_sign h).mpr (.inr (by norm_num))

#print axioms ContactReview.vertical_step
#print axioms ContactReview.gap_bound
#print axioms ContactReview.print_optimum
#print axioms ContactReview.print_stress
#print axioms FirstFlash.Path.trig
#print axioms FirstFlash.Path.sweep
#print axioms FirstFlash.Path.two_intervals
#print axioms FirstFlash.Path.rule
#print axioms FirstFlash.Path.ambiguity
#print axioms FirstFlash.Path.read_sign
#print axioms FirstFlash.Path.classify
#print axioms FirstFlash.Path.examples
#print axioms FirstFlash.Path.no_magnitude_reader
