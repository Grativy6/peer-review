import Refinement
import Ledger
import Peach
/-! Follow the same mixture. One step may be any fixed number of heat ticks. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
open SiteFloor
namespace AfterStep
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i


section General
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (sym : ∀ w y, inner ℂ (T w) y = inner ℂ w (T y))

def lengthSq (w : H) (t : ℕ) := ‖(T^t) w‖^2

include sym in
theorem curve (w : H) (k : ℕ) :
    lengthSq T w (k+1)^2 ≤ lengthSq T w k * lengthSq T w (k+2) := by
  have e := TurnBack.convex (T^2) w T sym rfl k
  simp only [fun l => TurnBack.moments (T^2) w T sym rfl l] at e
  exact e

end General

def stride (i : ℕ × ℕ) (a : ℕ) := (LongClock.trans B i)^a

theorem selfadj (i : ℕ × ℕ) (a : ℕ) (v w : series i) :
    inner ℂ (stride B i a v) w = inner ℂ v (stride B i a w) :=
  ShortTime.symmetric_power _ (ProbeBridge.symm_norm _ _ _
    (B.spacing_pos (cell i)) (B.physical (cell i))).1 _ v w

theorem faithful (i : ℕ × ℕ) (a : ℕ) : Function.Injective (stride B i a) := by
  obtain ⟨sa,nn,_,_,eq,_⟩ := B.physical (cell i)
  obtain ⟨sg,gen⟩ := heat_laws _ sa nn
  have ha := B.spacing_pos (cell i)
  unfold stride LongClock.trans
  rw [← eq,semigroup_block_power sg ha.le]
  exact selfAdjoint_semigroup_injective sg _ sa gen (mul_nonneg (Nat.cast_nonneg _) ha.le)

theorem steps (i : ℕ × ℕ) (a t : ℕ) : (stride B i a)^t = stride B i (a*t) := by
  unfold stride
  rw [pow_mul]

theorem live {v : series i} (nz : v ≠ 0) (a t : ℕ) :
    0 < lengthSq (stride B i a) v t := by
  unfold lengthSq
  rw [steps]
  have e : stride B i (a*t) v ≠ 0 := fun h => nz (faithful B i _ (h.trans (map_zero _).symm))
  exact sq_pos_of_pos (norm_pos_iff.mpr e)

theorem represents_later {v : series i} {F : C(Config i,ℂ)}
    (id : Represents B i v F) (a t : ℕ) :
    ∃ ψ : C(Config i,ℂ), Represents B i (((stride B i a)^t) v) ψ := by
  rw [steps]
  unfold stride
  cases a*t with
  | zero => rw [pow_zero,one_apply_eq_self];exact ⟨_,id⟩
  | succ k =>
    rw [pow_succ',mul_apply_eq_comp]
    exact BothTurns.realize (suHaar 2) π₂ (MatrixFamily.rep_continuous (definingFamily 2))
      (B.d (cell i)) (LongClock.trans B i) (B.step (cell i)) _

theorem window_score {v : series i} {F : C(Config i,ℂ)}
    (ev : evenSite i) {m M : ℝ} {n : ℕ} (par : Parameters B i m M n)
    (nz : v ≠ 0) (h : inner ℂ (vac B i) v = 0) (id : Represents B i v F) (a : ℕ) :
    ∃ J : ℕ → ℝ, (∀ t, ∃ (ψ : C(Config i,ℂ)) (p : Plan i (beta u i)),
      p.full ∧ Represents B i (((stride B i a)^t) v) ψ ∧ J t = RareResponse.reading B i p ψ) ∧
      ∀ t s : ℕ, fractionAt i m M n *
        (‖stride B i a v‖^2 / ‖v‖^2)^s * ‖(stride B i a ^ t) v‖^2 ≤ J (t+s) := by
  choose ψ rep using represents_later B id a
  have zero (t : ℕ) : inner ℂ (vac B i) (((stride B i a)^t) v) = 0 := by
    rw [steps,stride,persistent B i]
    exact h
  obtain ⟨mp,lo,hi,np,bn⟩ := par
  choose p full le using fun t => uniform_at B ev mp lo hi np bn (zero t) (rep t)
  refine ⟨fun t => RareResponse.reading B i (p t) (ψ t),
    fun t => ⟨ψ t,p t,full t,rep t,rfl⟩,?_⟩
  let c := ‖stride B i a v‖^2 / ‖v‖^2
  have first : lengthSq (stride B i a) v 0 * c ≤ lengthSq (stride B i a) v 1 := by
    simp only [lengthSq,pow_zero,one_apply_eq_self,pow_one,c]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))]
  have hb := SiteFloor.positive (i:=i) mp (mp.trans_le ((lo 1).trans (hi 1))) np
  exact observed _ (live B nz a) (curve _ (selfadj B i a) v)
    (show 0 ≤ c from div_nonneg (sq_nonneg _) (sq_nonneg _)) first _ hb.le le

#print axioms curve
#print axioms selfadj
#print axioms faithful
#print axioms steps
#print axioms live
#print axioms represents_later
#print axioms window_score
end AfterStep
