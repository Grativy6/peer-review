import CenterPlane
import Cover
/-! A single admissible link with every other turn idle is a full plan. -/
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


def allowed (u : ℕ → ℝ) (i : ℕ × ℕ) : Set (SU 2) :=
  {g | Size π₂ g (radius (beta u i))}

include B in
theorem fixed_plan (ev : evenSite i) (j : Edge i) {g : SU 2} (gs : g ∈ allowed u i) :
    ∃ p : Plan i (beta u i), p.full ∧ p.rot j = g ∧
      (∀ l, l ≠ j → p.rot l = 1) ∧ ∀ k ∈ p.turns j, k = 1 := by
  let r := fun l : Edge i => if l=j then g else 1
  have sz (l) : Size π₂ (r l) (radius (beta u i)) := by
    by_cases h : l=j
    · simpa only [r,h,ite_true] using (show Size π₂ g (radius (beta u i)) from gs)
    simp only [r,ite_eq_right h]
    intro z
    rw [map_one]
    change ‖z-z‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg (radius_exact (B.coupling_pos (cell i))).1.le (norm_nonneg z)
  let p : Plan i (beta u i) := ⟨ev,r,sz,fun k l => k ≠ l,fun _ _ ne _ => Or.inl ne⟩
  refine ⟨p,fun _ _ ne _ => ne,by simp [p,r],fun l h => by simp [p,r,h],?_⟩
  rintro _ ⟨l,h,rfl⟩
  have ne : l ≠ j := Ne.symm h
  change AllAtOnce.turn l (r l) = 1
  simp only [r,ite_eq_right ne,idle]

theorem single (ev : evenSite i) {m M : ℝ} (mp : 0 < m)
    (lo : ∀ x, m ≤ weight (wave B i) x) (hi : ∀ x, weight (wave B i) x ≤ M)
    (F : C(Config i,ℂ)) (j : Edge i) {g : SU 2} (gs : g ∈ allowed u i) :
    ∃ p : Plan i (beta u i), p.full ∧
      m^2 * distMove ν F (AllAtOnce.turn j g)^2 ≤ M * reading B i p F := by
  obtain ⟨p,full,active,rest,hs⟩ := fixed_plan B ev j gs
  refine ⟨p,full,?_⟩
  rw [dist_sq,RareResponse.reading,Finset.sum_eq_single j,active,← mul_assoc]
  · exact isolate ν (wave B i) _ _ mp lo hi hs F
  · intro k _ ne
    rw [rest k ne,idle]
    simp [RareResponse.value,rowValue,Pool.avg,Pool.diff]
  · simp

#print axioms fixed_plan
#print axioms single
end SiteFloor
