import Budget
import Riffle
import Six

open Filter Topology

example : Six.scores (Six.move [1,4,2,3,5]) = [6,6,3,3,6,6] :=
  Six.tie_example.2.1

example : 64 * ((List.range 32).map fun i => Six.credit (Six.riff i)).sum =
    61 * (32 * 60) := Six.one_shuffle

example : Six.weighted (1 / 2) = 61 / 64 := by
  rw [Six.exact_game]
  norm_num

example : Six.weighted (1 / 4) = 385 / 512 := by
  rw [Six.exact_game]
  norm_num

example : 9267 * 16^51 < 10000 * (16^51 + 14^51 - 2 * 15^51 : ℕ) :=
  CardRank.simple_three

/-- 52 cards means D = 50. The input is a paired move system. -/
example {E : Type} [Fintype E] (g : Riffle.Pairs E) :
    Tendsto (fun m : ℕ => g.advantage 50 ((1/2 : ℝ)^(m+1)) /
      g.advantage 50 ((1/2 : ℝ)^m)) atTop (𝓝 (1/2 : ℝ)) := g.halving 50

#print axioms CardRank.marked_jump
#print axioms CardRank.rank_improves
#print axioms CardRank.local_bound
#print axioms CardRank.rebase_ok
#print axioms CardRank.key_rotation
#print axioms CardRank.total_score
#print axioms CardRank.guaranteed
#print axioms CardRank.simple_two
#print axioms CardRank.simple_three
#print axioms Riffle.adjacent
#print axioms Riffle.pair_sum
#print axioms Riffle.Pairs.factor
#print axioms Riffle.Pairs.first_positive
#print axioms Riffle.Pairs.halving
#print axioms Riffle.Pairs.odd
#print axioms Six.coverage
#print axioms Six.table
#print axioms Six.four_exceptions
#print axioms Six.one_shuffle
#print axioms Six.exact_game
