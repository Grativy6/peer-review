import WinningRate
/-! Keep the selected label fixed for the follow-up reading. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace StandingRoom
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open BothTurns LongClock LastSignal YM.Mosco
open Real (exp exp_pos)
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable (z : ℕ → ∀ i, series i)

def wait (i : ℕ × ℕ) (b : ℕ) := (LongClock.trans B i) ^ (b*k (mesh A i))

theorem firm (i : ℕ × ℕ) (b : ℕ) : ShortTime.Firm (wait B i b) := by
  obtain ⟨sa,nn,_,_,eq,_⟩ := B.physical (cell i)
  have ha := B.spacing_pos (cell i)
  have ht : 0 ≤ ((b*k (mesh A i):ℕ):ℝ)*mesh A i :=
    mul_nonneg (Nat.cast_nonneg _) ha.le
  unfold wait LongClock.trans
  rw [← eq,semigroup_block_power (heat_laws _ sa nn).1 ha.le]
  exact (ShortTime.heat_law _ sa nn).firm ht

theorem symmetric (i : ℕ × ℕ) (b : ℕ) (x y : series i) :
    inner ℂ (wait B i b x) y = inner ℂ x (wait B i b y) :=
  ShortTime.symmetric_power _ (ProbeBridge.symm_norm _ _ _
    (B.spacing_pos (cell i)) (B.physical (cell i))).1 _ x y

theorem wait_return (i : ℕ × ℕ) (n b : ℕ) :
    ‖wait B i b (chosen B z i n)‖^2 =
      arrival B (champion B z i n) (n+1+b) i := by
  have sym := (ProbeBridge.symm_norm _ _ _ (B.spacing_pos (cell i)) (B.physical (cell i))).1
  rw [arrival,LastSignal.index,mul_assoc,TurnBack.twice _ _ sym]
  unfold wait chosen prepared
  rw [← mul_apply_eq_comp,← pow_add,show b*k (mesh A i)+(n+2)*k (mesh A i) =
    (n+1+b+1)*k (mesh A i) by ring]

def slow (i : ℕ × ℕ) (n : ℕ) (p : ℝ) :=
  ¬ Pass (board B z i) (winner B z i) p (fun _ => 0) n

theorem future (i : ℕ × ℕ) (n : ℕ) {p : ℝ} (hp : 0 < p)
    (lag : slow B z i n p) (b : ℕ) :
    0 < ‖chosen B z i n‖^2 ∧
      p^b*‖chosen B z i n‖^2 ≤ ‖wait B i b (chosen B z i n)‖^2 := by
  let j := winner B z i n
  let f := board B z i j
  have h : Shape f := board_shape B z i j
  have vi : p*f n < f (n+1) := by
    unfold slow Pass at lag
    rw [add_zero] at lag
    exact lt_of_not_ge lag
  have lo : 0 < f (n+1) := (mul_nonneg hp.le (h.pos n)).trans_lt vi
  have step : p*f (n+1) < f (n+2) := by
    by_contra! bad
    exact vi.not_ge (PairedRate.half_chain f h.pos h.square hp bad n (Nat.le_succ _))
  have e := LastSignal.reverse_steps f h.pos h.square hp step b
  have d : 0 < 1+arrival B (z j) 0 i :=
    add_pos_of_pos_of_nonneg zero_lt_one (board_pos _ _ _ _ _)
  rw [raw_chosen,wait_return]
  refine ⟨(div_pos_iff_of_pos_right d).mp lo,?_⟩
  unfold f board at e
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right d] at e
  exact e

#print axioms firm
#print axioms symmetric
#print axioms wait_return
#print axioms future
end StandingRoom
