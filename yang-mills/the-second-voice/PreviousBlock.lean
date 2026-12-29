import PairTest
/-! The unit of physical time immediately before the prepared winner. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace SecondVoice
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open StandingRoom BothTurns LastSignal LongClock YM.Mosco
open Real (exp exp_pos log)
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

variable (z : ℕ → ∀ i, series i)

abbrev old (i : ℕ × ℕ) (n : ℕ) := LastSignal.entry B z i n

theorem reheated (i : ℕ × ℕ) (n : ℕ) :
    wait B i 1 (old B z i n) = chosen B z i n := by
  unfold wait
  rw [one_mul]
  exact LastSignal.prep B z i n

theorem previous_norm (i : ℕ × ℕ) (n b : ℕ) :
    ‖wait B i b (old B z i n)‖^2 =
      arrival B (champion B z i n) (n+b) i := by
  have sym := (ProbeBridge.symm_norm _ _ _ (B.spacing_pos (cell i)) (B.physical (cell i))).1
  rw [arrival,LastSignal.index,mul_assoc,TurnBack.twice _ _ sym]
  unfold wait old LastSignal.entry champion
  rw [← mul_apply_eq_comp,← pow_add,show b*k (mesh A i)+(n+1)*k (mesh A i) =
    (n+b+1)*k (mesh A i) by ring]

theorem base (i : ℕ × ℕ) (n : ℕ) :
    ‖old B z i n‖^2 = arrival B (champion B z i n) n i := by
  simpa only [wait,zero_mul,pow_zero,one_apply_eq_self,Nat.add_zero] using previous_norm B z i n 0

theorem compose (i : ℕ × ℕ) (a b : ℕ) (v : series i) :
    wait B i a (wait B i b v) = wait B i (a+b) v := by
  rw [wait,wait,wait,add_mul,pow_add,mul_apply_eq_comp]

theorem twice_wait (i : ℕ × ℕ) (v : series i) :
    (inner ℂ (wait B i 2 v) v).re = ‖wait B i 1 v‖^2 := by
  rw [← compose B i 1 1,symmetric, norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

theorem cost_back (i : ℕ × ℕ) (v : series i) {m : ℝ} (hm : 0 < m)
    (test : 2*m*mesh A i*‖wait B i 1 v‖^2 ≤ cost B i (wait B i 1 v)) :
    ‖wait B i 1 v‖^2 ≤ q m * ‖v‖^2 := by
  let T := LongClock.trans B i
  let a := mesh A i
  have ha := B.spacing_pos (cell i)
  have sym := (ProbeBridge.symm_norm _ _ _ ha (B.physical (cell i))).1
  have cap : returnAt T v (2*k a+1) ≤ exp (-m*a)*returnAt T v (2*k a) := by
    rw [PairedRate.odd_return _ _ sym,TurnBack.twice _ _ sym]
    rw [cost_eq] at test
    unfold wait at test
    rw [one_mul] at test
    change 2*m*a*‖(T^k a) v‖^2 ≤ 2*(‖(T^k a) v‖^2-
      (inner ℂ ((T^k a) v) (T ((T^k a) v))).re) at test
    linarith only [test,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-m*a))
      (sq_nonneg ‖(T^k a) v‖)]
  have lines := PairedRate.half_chain (returnAt T v)
    (LongClock.returns T v ha (B.law (cell i))).pos
    (paired T v ha (B.law (cell i))) (exp_pos _) cap
  have c := TurnBack.consecutive _ _ (exp_pos _) lines 0 (2*k a)
    (Nat.zero_le _) (Nat.le_succ _)
  rw [TurnBack.twice _ _ sym,show returnAt T v 0 = ‖v‖^2 by
    rw [returnAt,pow_zero,one_apply_eq_self,norm_sq_eq_re_inner (𝕜:=ℂ)];rfl,
    Nat.sub_zero,mul_comm] at c
  rw [wait,one_mul]
  exact c.trans (mul_le_mul_of_nonneg_right (LastSignal.window ha hm).2 (sq_nonneg _))

#print axioms reheated
#print axioms previous_norm
#print axioms base
#print axioms compose
#print axioms twice_wait
#print axioms cost_back
end SecondVoice
