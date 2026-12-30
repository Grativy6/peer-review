import Protect
import Always
/-! Choose the protected link and give it an arbitrary admissible competitor.
The original After Any Step plan constructor is used with two-sided budgets. -/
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

def delta (F : C(Config i,ℂ)) (b : Bool) (j : Edge i) (g : SU 2) :=
  stepEnergy ν (weight (wave B i)) (part F b) (AllAtOnce.turn j g)

theorem named (ev : evenSite i) {n : ℕ} (_hn : 0 < n) (bn : Budget (allowed u i) n)
    (F : C(Config i,ℂ)) (b : Bool) (j : Edge i) (g₀ : SU 2) (good : g₀ ∈ allowed u i) :
    ∃ p r, Ready B F b p r ∧
      signed B F b p r j = rowMass B r j ∧
      delta B F b j g₀ ≤ rowMass B r j ∧
      rowMass B r j = delta B F b j (p.rot j) ∧
      spread ν (weight (wave B i)) (part F b) ≤ (contrast u i)^2*(n:ℝ)^2*size B r ∧
      size B r ≤ 2*(1+contrast u i)*spread ν (weight (wave B i)) (part F b) := by
  let T := fun j : Edge i => (AllAtOnce.turn j : SU 2 → Config i)
  have ct (j) : Continuous (T j) := by
    apply continuous_pi
    intro k
    by_cases e : k=j <;> simp [T,AllAtOnce.turn,e,continuous_const,continuous_id']
  have mult (j) (g h : SU 2) : T j (g*h) = T j g*T j h := by
    funext k
    by_cases e : k=j <;> simp [T,AllAtOnce.turn,e]
  have com (j k) (ne : j ≠ k) (g h : SU 2) : T j g*T k h=T k h*T j g :=
    AllAtOnce.commute ne g h
  have ac : IsCompact (allowed u i) :=
    (closed_size π₂ (MatrixFamily.rep_continuous (definingFamily 2)) _).isCompact
  have an : (allowed u i).Nonempty := Filter.nonempty_of_mem
    (show allowed u i ∈ 𝓝 (1 : SU 2) from sizes π₂
      (MatrixFamily.rep_continuous (definingFamily 2)) (radius_exact (B.coupling_pos _)).1)
  have rp : 0 < contrast u i := Real.exp_pos _
  obtain ⟨y,a,hy,ha,pairs,le,upper,major,exactRow⟩ := protect ν (suHaar 2) T ct mult (idle (i:=i)) com
    (wc (wave B i)) (fun x => wpos _ x ((B.d (cell i)).pos _)) rp
    (fun j g x => one_link B j g x) bn ac an (part F b) j g₀ good
  let p : Plan i (beta u i) := ⟨ev,fun j => (a j).1,fun j => (ha j).1,
    fun j k => quiet T k (a j).2,fun j k ne _ => (pairs j k ne).symm⟩
  rw [vanish B hy,zero_add] at le
  rw [vanish B hy,sub_zero] at upper
  refine ⟨p,fun k => (a k).2,?_,?_,major,?_,le,upper⟩
  · intro l
    refine ⟨?_,(ha l).2⟩
    rintro _ ⟨k,ok,rfl⟩ x
    exact ok _ x
  · apply integral_congr_ae
    filter_upwards with x
    change weight (wave B i) x * (a j).2 x *
      (part F b x - part F b (T j (a j).1*x)) = weight (wave B i) x * ((a j).2 x)^2
    rw [← exactRow x,sq,mul_assoc]
  · apply integral_congr_ae
    filter_upwards with x
    change weight (wave B i) x * ((a j).2 x)^2 = _
    rw [exactRow]

#print axioms named
end Guard
