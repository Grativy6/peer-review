import Loss
import Winners
/-! Total isolated charge before enforcing simultaneous permissions.
The difference is a sum of explicit weighted squares. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
namespace SiteFloor
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i

variable {m M : ℝ} {n : ℕ}

def apart (p : Plan i (beta u i)) (F : C(Config i,ℂ)) :=
  AllAtOnce.price * ∑ j : Edge i,
    value ν (wave B i) (Real.exp 1) (AllAtOnce.turn j (p.rot j)) ∅ F

def erased (p : Plan i (beta u i)) (F : C(Config i,ℂ)) :=
  AllAtOnce.price * ∑ j : Edge i,
    (hidden ν (p.turns j) (wave B i) (Real.exp 1) (AllAtOnce.turn j (p.rot j)) (fun x => (F x).re)
    + hidden ν (p.turns j) (wave B i) (Real.exp 1) (AllAtOnce.turn j (p.rot j)) (fun x => (F x).im))

theorem books (p : Plan i (beta u i)) (F : C(Config i,ℂ)) :
    apart B p F = RareResponse.reading B i p F + erased B p F := by
  unfold apart RareResponse.reading erased
  rw [← mul_add,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have t {l : Config i → ℝ} (cl : Continuous l) := account ν (p.turns j) (wave B i)
    (B.d (cell i)).pos (Real.exp_pos 1) (AllAtOnce.turn j (p.rot j)) cl
  unfold value
  rw [t (l:=fun x => (F x).re) (by fun_prop),t (l:=fun x => (F x).im) (by fun_prop)]
  ring

theorem hidden_nonnegative (p : Plan i (beta u i)) (F : C(Config i,ℂ)) :
    0 ≤ erased B p F := by
  have w x := wpos (wave B i) x ((B.d (cell i)).pos x)
  have each (j : Edge i) (l : Config i → ℝ) :
      0 ≤ hidden ν (p.turns j) (wave B i) (Real.exp 1) (AllAtOnce.turn j (p.rot j)) l := by
    unfold hidden penalty
    apply integral_nonneg
    intro x
    exact mul_nonneg (mul_nonneg (by positivity)
      (add_nonneg (w _).le (mul_nonneg (Real.exp_pos _).le (w _).le))) (sq_nonneg _)
  exact mul_nonneg price_pos.le (Finset.sum_nonneg fun j _ => add_nonneg (each j _) (each j _))

def separateRate (m M : ℝ) (n : ℕ) := m^2 / (2 * (n:ℝ)^2 * M^2)

theorem all_links (ev : evenSite i) (par : Parameters B i m M n)
    {v : series i} (orth : inner ℂ (vac B i) v = 0)
    {F : C(Config i,ℂ)} (id : Represents B i v F) :
    ∃ p : Plan i (beta u i), p.full ∧ separateRate m M n * ‖v‖^2 ≤ apart B p F := by
  obtain ⟨mp,lo,hi,np,bn⟩ := par
  have hp := mp.trans_le ((lo 1).trans (hi 1))
  obtain ⟨z,big⟩ := centered_move B orth id hp hi
  choose rot sz top using peaks π₂ (MatrixFamily.rep_continuous (definingFamily 2)) ν F
    (radius_exact (B.coupling_pos (cell i))).1.le
  let p : Plan i (beta u i) := ⟨ev,rot,sz,fun j k => j ≠ k,fun _ _ ne _ => Or.inl ne⟩
  let b := fun j => distMove ν F (AllAtOnce.turn j (rot j))^2
  have total := big.trans (sum_cover ν F bn b (fun _ => sq_nonneg _) top z)
  simp only [← Finset.mul_sum] at total
  have bound : m^2 * (∑ j, b j) ≤ M * apart B p F := by
    unfold apart
    rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    unfold b
    rw [dist_sq]
    exact isolate ν (wave B i) _ ∅ mp lo hi (by simp) F
  refine ⟨p,fun _ _ ne _ => ne,?_⟩
  rw [separateRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have t := (div_le_iff₀ hp).mp total
  linarith only [mul_le_mul_of_nonneg_left t (sq_nonneg m),
    mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*(n:ℝ)^2*M by positivity)]

theorem ledger_pair (ev : evenSite i) (par : Parameters B i m M n)
    (z : ℕ → ∀ i, series i) (j l : ℕ) (pos : 0 < startArea B z i j l) :
    ∃ v ∈ Submodule.span ℂ ({wait B i 1 (chosen B z i j),wait B i 1 (chosen B z i l)} : Set (series i)),
      v ≠ 0 ∧ ∃ (F : C(Config i,ℂ)) (p : Plan i (beta u i)), p.full ∧ Represents B i v F ∧
        separateRate m M n * ‖v‖^2 ≤ RareResponse.reading B i p F + erased B p F := by
  obtain ⟨v,mem,nz,h,F,id⟩ := centered_endpoint B (x:=chosen B z i j) (y:=chosen B z i l) pos
  obtain ⟨p,full,le⟩ := all_links B ev par h id
  exact ⟨v,mem,nz,F,p,full,id,le.trans_eq (books B p F)⟩

#print axioms books
#print axioms hidden_nonnegative
#print axioms all_links
#print axioms ledger_pair
end SiteFloor
