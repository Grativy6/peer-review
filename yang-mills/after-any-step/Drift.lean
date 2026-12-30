import Alignment
/-! Identify the signed obstruction. The unshifted residual integrates to zero. -/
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

theorem row_identity (F : C(Config i,ℝ)) (j : Edge i) (g : SU 2)
    (r : C(Config i,ℝ))
    (src : source ν (fun l => AllAtOnce.turn l) (weight (wave B i)) F j (g,r)) :
    ∃ (s : Finset (Edge i)) (f : C(Config i,ℝ)), j ∈ s ∧
      residualFree ν (fun l => AllAtOnce.turn l) (weight (wave B i)) F s f ∧
      (∀ x, r x = f x - f (AllAtOnce.turn j g*x)) ∧
      readingSize ν (weight (wave B i)) r - swing ν (wave B i) r (AllAtOnce.turn j g) F =
        ∫ x, weight (wave B i) x * r x * (F (AllAtOnce.turn j g*x) - f (AllAtOnce.turn j g*x)) ∂ν := by
  obtain ⟨s,f,js,hf,proj,e⟩ := src
  let w := weight (wave B i)
  let h := AllAtOnce.turn j g
  have cw : Continuous w := wc _
  have d (x) : r x = f x - f (h*x) := e x
  have flat (k) (hk : k ∉ s) :
      quiet (fun l => (AllAtOnce.turn l : SU 2 → Config i)) k r := by
    intro a x
    have n : j ≠ k := by intro b; subst k; exact hk js
    have eq : h * AllAtOnce.turn k a = AllAtOnce.turn k a * h := AllAtOnce.commute n g a
    rw [d,d,hf k hk,← mul_assoc,eq,mul_assoc,hf k hk]
  have zero := proj r flat
  have i₁ : Integrable (fun x => w x * (r x)^2) ν := int ν (by fun_prop)
  have i₂ : Integrable (fun x => w x*r x*(F x-F (h*x))) ν := int ν (by fun_prop)
  have i₃ : Integrable (fun x => w x*r x*(F (h*x)-f (h*x))) ν := int ν (by fun_prop)
  have i₄ : Integrable (fun x => r x*(w x*f x)) ν := int ν (by fun_prop)
  have i₅ : Integrable (fun x => r x*(w x*F x)) ν := int ν (by fun_prop)
  have e₁ : (∫ x,w x*(r x)^2 ∂ν) - (∫ x,w x*r x*(F x-F (h*x)) ∂ν) =
      (∫ x,w x*r x*(F (h*x)-f (h*x)) ∂ν) + ((∫ x,r x*(w x*f x) ∂ν) - (∫ x,r x*(w x*F x) ∂ν)) := by
    have aux : Integrable (fun x => r x*(w x*f x)-r x*(w x*F x)) ν := i₄.sub i₅
    rw [← integral_sub i₁ i₂,← integral_sub i₄ i₅,← integral_add i₃ aux]
    apply integral_congr_ae
    filter_upwards with x
    rw [d]
    ring
  refine ⟨s,f,js,proj,d,?_⟩
  change (∫ x,w x*(r x)^2 ∂ν) - (∫ x,w x*r x*(F x-F (h*x)) ∂ν) = _
  rw [e₁]
  change (∫ x,r x*(w x*F x) ∂ν) = (∫ x,r x*(w x*f x) ∂ν) at zero
  rw [zero,sub_self,add_zero]

def drift (F : C(Config i,ℂ)) (b : Bool) (p : Plan i (beta u i)) (r : Rows i) :=
  size B r - correlation B F b p r

theorem drift_bound {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)} {r : Rows i}
    (ok : Ready B F b p r) :
    (drift B F b p r - size B r)^2 ≤ contrast u i * size B r * RareResponse.reading B i p F := by
  let D := contrast u i * size B r
  let C := correlation B F b p r
  have cr : 0 < contrast u i := Real.exp_pos _
  have nn : 0 ≤ size B r :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun x =>
      mul_nonneg (wpos _ _ ((B.d (cell i)).pos x)).le (sq_nonneg _)
  unfold drift
  rw [sub_right_comm,sub_self,zero_sub,neg_sq]
  change C^2 ≤ D * _
  have bound (k : ℝ) : 2*k*C - k^2*D ≤ RareResponse.reading B i p F := by
    unfold D C
    rw [← mul_assoc (k^2)]
    exact row_bound B F b p r ok k
  rcases (mul_nonneg cr.le nn).eq_or_lt with e | h
  · have z : D = 0 := e.symm
    rw [z,zero_mul]
    by_contra! pos
    have t := bound ((RareResponse.reading B i p F+1)/(2*C))
    rw [z,mul_zero,sub_zero] at t
    have ne : C ≠ 0 := by intro k; simp [k] at pos
    field_simp at t
    linarith
  · have hd : 0 < D := h
    have t := bound (C / D)
    field_simp at t
    linarith

#print axioms row_identity
#print axioms drift_bound
end AfterStep
