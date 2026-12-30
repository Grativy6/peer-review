import Strongest
/-! Before choosing a protected reading, maximize its accessible difference.
The lower and upper size estimates are for the very same plan. -/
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


def mass (F : C(Config i,ℂ)) (b : Bool) :=
  AfterStep.spread ν (weight (wave B i)) (part F b)

def Peak (F : C(Config i,ℂ)) (b : Bool) (D : ℝ) :=
  (∃ j, ∃ g ∈ allowed u i, delta B F b j g = D) ∧
    ∀ j, ∀ g ∈ allowed u i, delta B F b j g ≤ D

def Champion (F : C(Config i,ℂ)) (b : Bool) (p : Plan i (beta u i)) (r : Rows i) (j : Edge i) :=
  Ready B F b p r ∧ 0 < rowMass B r j ∧ signed B F b p r j = rowMass B r j ∧
    Peak B F b (rowMass B r j)

theorem greatest {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)} {r : Rows i} {j : Edge i}
    (h : Champion B F b p r j)
    (p' : Plan i (beta u i)) (r' : Rows i) (k : Edge i)
    (clear : signed B F b p' r' k = rowMass B r' k) :
    rowMass B r' k ≤ rowMass B r j :=
  (protected_upper B clear).trans (h.2.2.2.2 k _ (p'.small k))

theorem best (ev : evenSite i) {n : ℕ} (hn : 0 < n) (bn : Budget (allowed u i) n)
    (F : C(Config i,ℂ)) (b : Bool) (live : 0 < mass B F b) :
    ∃ (p : Plan i (beta u i)) (r : Rows i) (j : Edge i), Champion B F b p r j ∧
      mass B F b ≤ contrast u i ^ 2 * (n:ℝ)^2 * size B r ∧
      size B r ≤ 2*(1+contrast u i)*mass B F b := by
  obtain ⟨j,g,ok,top⟩ := maximal B F b
  have pos := active_max B (b:=b) live top
  obtain ⟨p,r,ready,id,lo,eq,price₁,price₂⟩ := named B ev hn bn F b j g ok
  have same : delta B F b j g = rowMass B r j :=
    le_antisymm lo (eq.trans_le (top j _ (p.small j)))
  exact ⟨p,r,j,⟨ready,pos.trans_le lo,id,⟨⟨j,g,ok,same⟩,fun l h mem =>
    (top l h mem).trans_eq same⟩⟩,price₁,price₂⟩

theorem cap_signal {F : C(Config i,ℂ)} {v : series i} (id : Represents B i v F)
    (b : Bool) : mass B F b ≤ ‖v‖^2 := by
  let w := weight (wave B i)
  let f := part F b
  let m := ∫ x, w x * f x ∂ν
  have cw : Continuous w := wc _
  have cf := f.continuous
  have eq (x) : w x*(f x-m)^2 = w x*(f x)^2 - 2*m*(w x*f x) + m^2*w x := by ring
  have a : Integrable (fun x => w x*(f x)^2) ν := int ν (by fun_prop)
  have c : Integrable (fun x => 2*m*(w x*f x)) ν := int ν (by fun_prop)
  have d : Integrable (fun x => w x*(f x)^2 - 2*m*(w x*f x)) ν := a.sub c
  have unit : (∫ x,w x ∂ν) = 1 := unit_weight ν (wave B i) (B.d (cell i)).pos (B.d (cell i)).unit
  have cmp : mass B F b ≤ ∫ x, w x*(f x)^2 ∂ν := by
    change (∫ x,w x*(f x-m)^2 ∂ν) ≤ _
    simp_rw [eq]
    rw [integral_add d ((int ν cw).const_mul _), integral_sub a c,
      integral_const_mul, integral_const_mul,unit]
    change _ - 2*m*m + m^2*1 ≤ _
    nlinarith [sq_nonneg m]
  apply cmp.trans
  change _ ≤ ‖v.val‖^2
  unfold Represents at id
  rw [id,weight_norm ν (wave B i) F (B.d (cell i)).pos]
  have wc' := wc (wave B i)
  apply integral_mono a (int ν (by fun_prop))
  intro x
  apply mul_le_mul_of_nonneg_left _ (wpos _ _ ((B.d (cell i)).pos x)).le
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  cases b
  · exact (sq _).le.trans (le_add_of_nonneg_left (mul_self_nonneg _))
  · exact (sq _).le.trans (le_add_of_nonneg_right (mul_self_nonneg _))

#print axioms greatest
#print axioms best
#print axioms cap_signal
end Guard
