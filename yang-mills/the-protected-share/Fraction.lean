import GuardPrice
/-! A fixed-depth bracket and its extension to any finite list of
approximately protected rows, without using a worst case over whole boxes. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
open SiteFloor
open AfterStep Separate
open Listening
namespace Guard
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i


def K (u : ℕ → ℝ) (i : ℕ × ℕ) (n : ℕ) := contrast u i ^ 2 * (n:ℝ)^2
def H (u : ℕ → ℝ) (i : ℕ × ℕ) := 2*(1+contrast u i)
def L (u : ℕ → ℝ) (i : ℕ × ℕ) := (1+Real.exp 1)*contrast u i

structure Complete (n : ℕ) (F : C(Config i,ℂ)) (b : Bool)
    (p : Plan i (beta u i)) (r : Rows i) (j : Edge i) : Prop where
  top : Champion B F b p r j
  nonflat : 0 < mass B F b
  low : mass B F b ≤ K u i n * size B r
  high : size B r ≤ H u i * mass B F b

variable {n : ℕ} {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)} {r : Rows i} {j : Edge i}

theorem achieves (ev : evenSite i) (hn : 0 < n) (bn : Budget (allowed u i) n)
    (mp : 0 < mass B F b) :
    ∃ p r j, Complete B n F b p r j := by
  obtain ⟨p',r',k,top,lo,hi⟩ := best B ev hn bn F b mp
  exact ⟨p',r',k,top,mp,lo,hi⟩

theorem size_pos (a : Complete B n F b p r j) : 0 < size B r := by
  have hp : 0 ≤ K u i n := by unfold K contrast;positivity
  exact pos_of_mul_pos_right (a.nonflat.trans_le a.low) hp

theorem cost_pos (a : Complete B n F b p r j) : 0 < fullCost B p r :=
  pos_of_mul_pos_right ((size_pos B a).trans_le (totals B p r).1) (by positivity)

theorem fraction (hn : 0 < n) (a : Complete B n F b p r j) :
    (rowMass B r j / mass B F b)/H u i ≤ rowMass B r j / size B r ∧
    rowMass B r j / size B r ≤ K u i n*(rowMass B r j / mass B F b) :=
  two_sided a.nonflat a.top.2.1.le (size_pos B a) (by unfold K contrast; positivity)
    (by unfold H contrast; positivity) a.low a.high

theorem priced (a : Complete B n F b p r j) :
    (rowMass B r j / size B r) / L u i ≤ Listening.toll B p r j / fullCost B p r ∧
    Listening.toll B p r j / fullCost B p r ≤ L u i * (rowMass B r j / size B r) :=
  price_share a.top.2.1.le (size_pos B a) (toll_nonneg B p r j) (cost_pos B a)
    (by positivity) (Real.exp_pos _) (toll_lower B p r j) (toll_upper B p r j)
    (totals B p r).1 (totals B p r).2

theorem count_cap (a : Complete B n F b p r j) (p' : Plan i (beta u i))
    (r' : Rows i) (s : Finset (Edge i)) {t : ℝ} (ht : 0 ≤ t)
    (good : ∀ l ∈ s, t * rowMass B r' l ≤ |signed B F b p' r' l|) :
    t^2 * (∑ l ∈ s, rowMass B r' l) ≤ (s.card:ℝ) * rowMass B r j := by
  rw [Finset.mul_sum]
  have cap (l) (hl : l ∈ s) : t^2 * rowMass B r' l ≤ rowMass B r j :=
    (strong_row ht (good l hl) (square_test B F b p' r' l)).trans
      (a.top.2.2.2.2 l (p'.rot l) (p'.small l))
  exact (Finset.sum_le_sum cap).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

#print axioms achieves
#print axioms size_pos
#print axioms cost_pos
#print axioms fraction
#print axioms priced
#print axioms count_cap
end Guard
