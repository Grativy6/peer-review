import SpatialSum
import AreaStep
/-! A receipt has only spatial data, normalized by the current signal.
Its price is independent of the number of links tested. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
namespace AllAtOnce
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
open Real (exp exp_pos log)
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)



structure Panel (i : ℕ × ℕ) (β : ℝ) where
  links : Set (Edge i)
  sparse : SparseColumns links
  rot : links → SU 2
  size : ∀ j, Size π₂ (rot j) (radius β)
  mask : links → (Config i → ℝ)
  valid : Mask rot mask

def total (i : ℕ × ℕ) (p : Panel i (beta u i)) (F : C(Config i,ℂ)) :=
  ∑ j : p.links, signal (BothTurns.law i) (wave B i) (p.mask j) (turn j.val (p.rot j)) F

theorem measure (i : ℕ × ℕ) (p : Panel i (beta u i)) {v : series i} {F : C(Config i,ℂ)}
    (id : Represents B i v F) :
    total B i p F ≤ AllAtOnce.price * (‖v‖^2-‖LongClock.trans B i v‖^2) :=
  spatial_sum μ₂ π₂ hπ₂ (B.coupling_pos (cell i)) (B.d (cell i))
    _ (B.step (cell i)) (side_ge (cell i)) p.sparse p.rot p.mask p.valid p.size _ _ id

theorem contracts (i : ℕ × ℕ) (x : series i) : ‖LongClock.trans B i x‖ ≤ ‖x‖ := by
  obtain ⟨sa,nn,_,_,eq,_⟩ := B.physical (cell i)
  unfold LongClock.trans
  rw [← eq]
  exact (ShortTime.heat_law _ sa nn).con _ (B.spacing_pos _).le x

def Pays (i : ℕ × ℕ) (x y : series i) (d : ℝ) :=
  d = 0 ∨ ∃ v ∈ Submodule.span ℂ ({x,y} : Set (series i)), v ≠ 0 ∧
    ∃ (F : C(Config i,ℂ)) (p : Panel i (beta u i)),
      Represents B i v F ∧ d*AllAtOnce.price*‖v‖^2 ≤ total B i p F

theorem pays (i : ℕ × ℕ) (x y : series i) {d : ℝ} (cert : Pays B i x y d) :
    area2 (LongClock.trans B i x) (LongClock.trans B i y) ≤ (1-d)*area2 x y := by
  rcases cert with zero|⟨v,mem,nz,F,p,id,h⟩
  · rw [zero,sub_zero,one_mul]
    exact AllAtOnce.monotone _ (contracts B i) x y
  apply AllAtOnce.plane _ (contracts B i) x y v mem nz
  apply le_of_mul_le_mul_left _ price_pos
  linarith only [h,measure B i p id]

theorem pays_exp (i : ℕ × ℕ) (x y : series i) {d : ℝ} (cert : Pays B i x y d) :
    area2 (LongClock.trans B i x) (LongClock.trans B i y) ≤ exp (-d)*area2 x y :=
  (pays B i x y cert).trans (mul_le_mul_of_nonneg_right
    (by linarith only [Real.add_one_le_exp (-d)]) (area_nn x y))

#print axioms measure
#print axioms contracts
#print axioms pays
#print axioms pays_exp
end AllAtOnce
