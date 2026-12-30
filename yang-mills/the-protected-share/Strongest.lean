import Plan
/-! Any perfectly agreeing row is bounded by an ordinary single-link
difference on the original profile. A plan can realize that maximum exactly. -/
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


theorem maximal (F : C(Config i,ℂ)) (b : Bool) :
    ∃ j : Edge i, ∃ g ∈ allowed u i, ∀ k, ∀ h ∈ allowed u i, delta B F b k h ≤ delta B F b j g := by
  let A := allowed u i
  have ac : IsCompact A :=
    (closed_size π₂ (MatrixFamily.rep_continuous (definingFamily 2)) _).isCompact
  have an : A.Nonempty := Filter.nonempty_of_mem
    (show allowed u i ∈ 𝓝 (1 : SU 2) from sizes π₂
      (MatrixFamily.rep_continuous (definingFamily 2)) (radius_exact (B.coupling_pos _)).1)
  have c (k : Edge i) : Continuous (delta B F b k) := by
    have ck : Continuous (AllAtOnce.turn k : SU 2 → Config i) := by
      apply continuous_pi
      intro l
      by_cases e : l=k <;> simp [AllAtOnce.turn,e,continuous_const,continuous_id']
    have cw := wc (wave B i)
    have t : Continuous (Function.uncurry (fun g x => weight (wave B i) x *
        (part F b x - part F b (AllAtOnce.turn k g * x))^2)) := by
      unfold Function.uncurry
      fun_prop
    unfold delta stepEnergy
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ:=ν) t isCompact_univ)
  choose g ok peak using fun k => ac.exists_isMaxOn an (c k).continuousOn
  obtain ⟨j,_,top⟩ := Finset.univ.exists_max_image
    (fun k => delta B F b k (g k)) Finset.univ_nonempty
  exact ⟨j,g j,ok j,fun k h hm => (peak k hm).trans (top k (Finset.mem_univ k))⟩

theorem square_test (F : C(Config i,ℂ)) (b : Bool) (p : Plan i (beta u i)) (r : Rows i)
    (j : Edge i) (t : ℝ) :
    2*t*signed B F b p r j - t^2*rowMass B r j ≤ delta B F b j (p.rot j) := by
  let f := part F b
  let h := AllAtOnce.turn j (p.rot j)
  let w := weight (wave B i)
  let d := fun x => f x - f (h*x)
  have cd : Continuous d := by unfold d;fun_prop
  have cw : Continuous w := wc _
  have a : Integrable (fun x => 2*t*(w x*r j x*d x)) ν := int ν (by fun_prop)
  have c : Integrable (fun x => t^2*(w x*(r j x)^2)) ν := int ν (by fun_prop)
  change 2*t*(∫ x,w x*r j x*d x ∂ν) - t^2*(∫ x,w x*(r j x)^2 ∂ν) ≤ ∫ x,w x*(d x)^2 ∂ν
  rw [← integral_const_mul,← integral_const_mul,← integral_sub a c]
  apply integral_mono (a.sub c) (int ν (by fun_prop))
  intro x
  change 2*t*(w x*r j x*d x) - t^2*(w x*(r j x)^2) ≤ w x*(d x)^2
  linarith only [mul_nonneg (show 0 ≤ w x from (wpos _ _ ((B.d (cell i)).pos _)).le)
     (sq_nonneg (d x - t * r j x))]

theorem protected_upper {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)} {r : Rows i}
    {j : Edge i} (hit : signed B F b p r j = rowMass B r j) :
    rowMass B r j ≤ delta B F b j (p.rot j) := by
  have k := square_test B F b p r j 1
  rw [hit] at k
  linarith

theorem active_max {F : C(Config i,ℂ)} {b : Bool} (nonflat : 0 < spread ν (weight (wave B i)) (part F b))
    {j : Edge i} {g : SU 2}
    (top : ∀ k, ∀ h ∈ allowed u i, delta B F b k h ≤ delta B F b j g) : 0 < delta B F b j g := by
  let : ConnectedSpace (SU 2) := YM.Spin130.connected
  have nc : ∃ x y, part F b x ≠ part F b y := by
    by_contra! eq
    have all : ∀ k, AfterStep.quiet (fun l => (AllAtOnce.turn l : SU 2 → Config i)) k (part F b) :=
      fun _ _ _ => eq _ _
    exact nonflat.ne' (vanish B all)
  obtain ⟨k,z,diff⟩ := exists_nonconstant_link_slice (part F b) nc
  obtain ⟨h,hs,x,ne⟩ := exists_small_move (fun a => part F b (Function.update z k a)) diff
    (show allowed u i ∈ 𝓝 (1 : SU 2) from sizes π₂
      (MatrixFamily.rep_continuous (definingFamily 2)) (radius_exact (B.coupling_pos _)).1)
  let y := Function.update z k x
  have e : AllAtOnce.turn k h * y = Function.update z k (h*x) := by
    funext l
    by_cases a : l=k <;> simp [AllAtOnce.turn,y,a]
  have neq : part F b y ≠ part F b (AllAtOnce.turn k h*y) := by rw [e];exact ne
  have cw := wc (wave B i)
  have pw u := wpos (wave B i) u ((B.d (cell i)).pos u)
  apply lt_of_lt_of_le _ (top k h hs)
  unfold delta stepEnergy
  exact integral_pos_of_integrable_nonneg_ne_zero (by fun_prop) (int ν (by fun_prop))
    (fun u => mul_nonneg (pw u).le (sq_nonneg _)) (x:=y)
    (mul_ne_zero (pw y).ne' (pow_ne_zero 2 (sub_ne_zero.mpr neq)))

#print axioms maximal
#print axioms square_test
#print axioms protected_upper
#print axioms active_max
end Guard
