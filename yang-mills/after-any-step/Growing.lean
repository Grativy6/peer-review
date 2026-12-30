import Drift
import Anywhere
/-! Constants chosen before volume and delay. The remaining term is signed alignment. -/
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


theorem transfer {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)}
    {r : Rows i} (ok : Ready B F b p r)
    {x : ℝ} (xs : 0 < x) (floor : x ≤ size B r) {t : ℝ}
    (survive : t * size B r ≤ |drift B F b p r - size B r|) (ht : 0 ≤ t) :
    t^2 / contrast u i * x ≤ RareResponse.reading B i p F := by
  have hp : 0 < contrast u i := Real.exp_pos _
  have sp := xs.trans_le floor
  have h := pow_le_pow_left₀ (mul_nonneg ht sp.le) survive 2
  rw [sq_abs,mul_pow] at h
  apply (mul_le_mul_of_nonneg_left floor (div_nonneg (sq_nonneg t) hp.le)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ sp
  linarith only [h,drift_bound B ok]

def OnPlane (z : ℕ → ∀ i, series i) (i : ℕ × ℕ) (j n : ℕ) (v : series i) :=
  v ∈ Submodule.span ℂ ({wait B i 1 (chosen B z i j),wait B i 1 (chosen B z i n)}: Set (series i)) ∧
    v ≠ 0 ∧ inner ℂ (vac B i) v = 0

theorem all_boxes (l : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ V : ℕ, evenSite (l,V) →
      ∀ (z : ℕ → ∀ i, series i) (j n : ℕ), 0 < startArea B z (l,V) j n →
      ∃ v, OnPlane B z (l,V) j n v ∧ ∀ t : ℕ,
      let y := ((LongClock.trans B (l,V))^t) v
      0 < ‖y‖^2 ∧ ∃ (F : C(Config (l,V),ℂ)) (b : Bool) (p : Plan (l,V) (beta u (l,V)))
        (r : Rows (l,V)), Represents B (l,V) y F ∧ Ready B F b p r ∧
        α * ‖y‖^2 ≤ size B r ∧
        ∀ θ : ℝ, 0 ≤ θ → RareResponse.reading B (l,V) p F <
          (θ^2 / contrast u (l,0) * α) * ‖y‖^2 →
          |drift B F b p r / size B r - 1| < θ := by
  obtain ⟨α,ha,h⟩ := volume B l
  refine ⟨α,ha,?_⟩
  intro V ev z j n pos
  obtain ⟨v,mem,nz,orth,F,id⟩ := centered_endpoint B
    (x:=chosen B z (l,V) j) (y:=chosen B z (l,V) n) pos
  refine ⟨v,⟨mem,nz,orth⟩,?_⟩
  intro t y
  have hy : 0 < ‖y‖^2 := by simpa only [lengthSq,stride,pow_one] using live B nz 1 t
  have cen : inner ℂ (vac B (l,V)) y = 0 := (persistent B (l,V) t v).trans orth
  obtain ⟨ψ,rep⟩ := represents_later B id 1 t
  simp only [stride,pow_one] at rep
  obtain ⟨b,p,r,ok,sz⟩ := h V ev y cen ψ rep
  refine ⟨hy,ψ,b,p,r,rep,ok,sz,?_⟩
  intro θ ht small
  have sp := (mul_pos ha hy).trans_le sz
  rw [div_sub_one sp.ne',abs_div,abs_of_pos sp,div_lt_iff₀ sp]
  apply lt_of_not_ge
  intro large
  apply small.not_ge
  rw [mul_assoc]
  exact transfer B ok (mul_pos ha hy) sz large ht

variable (z : ℕ → ∀ i, series i)

def Aligned (i : ℕ × ℕ) (j n : ℕ) (d : ℝ) :=
  ∃ v, OnPlane B z i j n v ∧ ∃ (t : ℕ) (F : C(Config i,ℂ))
    (b : Bool) (p : Plan i (beta u i)) (r : Rows i) (θ : ℝ),
    let y := ((LongClock.trans B i)^t) v
    Represents B i y F ∧ Ready B F b p r ∧ 0 ≤ θ ∧ 0 < size B r ∧
    θ * size B r ≤ |drift B F b p r - size B r| ∧
    d * mesh A i * ‖y‖^2 ≤ θ^2 / contrast u i * size B r

theorem into_delay {j n : ℕ} {d : ℝ} (hit : Aligned B z i j n d) :
    Delayed B z i j n d := by
  obtain ⟨v,⟨mem,nz,_⟩,t,F,b,p,r,θ,rep,ok,ht,sp,align,le⟩ := hit
  exact ⟨v,mem,nz,t,F,p,rep,le.trans (transfer B ok sp le_rfl align ht)⟩

#print axioms transfer
#print axioms all_boxes
#print axioms into_delay
end AfterStep
