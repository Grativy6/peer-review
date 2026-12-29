import WilsonArms

/-!
A positive separation for each live matched word is automatic.
A common lower bound over a form-dense set is precisely a gap
criterion. These propositions must not be interchanged.
-/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace LongClock
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open YM.Mosco Real
variable {X : Type*} [AddCommGroup X] [Module ℂ X]
    (p : PositiveForm X) (L : ℝ → X →ₗ[ℂ] X) (o : X)
    (D : p.Space →ₗ.[ℂ] p.Space) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
    (unit : p.q o o = 1) (ker : D.ker = ℂ ∙ p.insert o)
    (act : ∀ t, 0 ≤ t → ∀ y, heatFlow D sa nn t (p.insert y) = p.insert (L t y))

def moved (x : X) := 2*(p.connectedValue L o x 2-p.connectedValue L o x 4)

include unit ker act in
theorem strict (x : X) (live : 0 < p.connectedValue L o x 2) :
    0 < moved p L o x := by
  let v := p.insert x - kernelProjection D sa (p.insert x)
  let S := heatFlow D sa nn
  have law := ShortTime.heat_law D sa nn
  obtain ⟨sg,gen⟩ := heat_laws D sa nn
  have val := PhysicalCap.centering p L o D sa nn unit ker act
  have y2 : p.connectedValue L o x 2 = ‖S 1 v‖^2 := by
    rw [val _ _ (by norm_num),PhysicalCap.half law _ _ (by norm_num),
      show (2:ℝ)/2=1 by norm_num]
  have y4 : p.connectedValue L o x 4 = ‖S 1 (S 1 v)‖^2 := by
    rw [val _ _ (by norm_num),PhysicalCap.half law _ _ (by norm_num),
      show (4:ℝ)/2=1+1 by norm_num,sg.add_apply 1 zero_le_one 1 zero_le_one]
  have h0 : S 1 v ≠ 0 := by
    intro e
    rw [y2,e,norm_zero] at live
    norm_num at live
  have ht : S 1 v ∈ D.kerᗮ :=
    orbit_mem_complement sg D sa gen (sub_kernelProjection_mem_orthogonal D sa _) 1 zero_le_one
  have h : S 1 v - S 1 (S 1 v) ≠ 0 := by
    intro hyp
    have fixed := kernel_of_single_step sg D sa gen nn zero_lt_one
      (S 1 v) (sub_eq_zero.mp hyp).symm
    exact h0 (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal fixed ht))
  have w : ‖S 1 v-S 1 (S 1 v)‖^2 + ‖S 1 (S 1 v)‖^2 ≤ ‖S 1 v‖^2 :=
    law.firm zero_le_one (S 1 v)
  rw [moved,y2,y4]
  linarith only [w,sq_pos_of_pos (norm_pos_iff.mpr h)]

include unit ker act in
theorem uniform (A : Set X) (dense : p.FormDense A) (m : ℝ) (hm : 0 < m)
    (live : ∃ x, 0 < p.connectedValue L o x 1) :
    ContinuumSpectralConclusion D sa (heatFlow D sa nn) (p.insert o) m ↔
      ∀ x ∈ A, 2*(1-(exp (-m))^2)*p.connectedValue L o x 2 ≤ moved p L o x := by
  let v := fun x => p.insert x - kernelProjection D sa (p.insert x)
  let S := heatFlow D sa nn
  have law := ShortTime.heat_law D sa nn
  obtain ⟨sg,gen⟩ := heat_laws D sa nn
  have val := PhysicalCap.centering p L o D sa nn unit ker act
  have y2 (x : X) : p.connectedValue L o x 2 = ‖S 1 (v x)‖^2 := by
    rw [val _ _ (by norm_num),PhysicalCap.half law _ _ (by norm_num),
      show (2:ℝ)/2=1 by norm_num]
  have y4 (x : X) : p.connectedValue L o x 4 = ‖S 1 (S 1 (v x))‖^2 := by
    rw [val _ _ (by norm_num),PhysicalCap.half law _ _ (by norm_num),
      show (4:ℝ)/2=1+1 by norm_num,sg.add_apply 1 zero_le_one 1 zero_le_one]
  constructor
  · intro gap x _
    have ht : S 1 (v x) ∈ D.kerᗮ :=
      orbit_mem_complement sg D sa gen (sub_kernelProjection_mem_orthogonal D sa _) 1 zero_le_one
    have b : ‖S 1 (S 1 (v x))‖ ≤ exp (-m)*‖S 1 (v x)‖ := by
      simpa only [mul_one] using
        (centeredDecay_iff D sa m).mp gap.2.2.1.2.2.2 1 zero_le_one _ ht
    have e := pow_le_pow_left₀ (norm_nonneg _) b 2
    rw [mul_pow] at e
    rw [moved,y2,y4]
    linarith only [e]
  · intro test
    apply (Later.two p L o D sa nn unit ker act A dense m hm live).mpr
    intro x hx
    have t := test x hx
    unfold moved at t
    rw [y2,y4] at t
    have b : ‖S 1 (S 1 (v x))‖ ≤ exp (-m)*‖S 1 (v x)‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow]
      linarith only [t]
    let z := S (1/2) (v x)
    have eq : S 1 z = S (1/2) (S 1 (v x)) := by
      unfold z S
      rw [← sg.add_apply 1 zero_le_one _ (by norm_num),add_comm,sg.add_apply _ (by norm_num) 1 zero_le_one]
    have id : ‖S 1 z‖^2 = (inner ℂ (S 1 (v x)) (S 1 (S 1 (v x)))).re := by
      rw [eq]
      exact (PhysicalCap.half law _ 1 zero_le_one).symm
    have cap : ‖S 1 z‖^2 ≤ (inner ℂ z (S 1 z)).re * exp (-m) := by
      rw [id]
      have z2 : (inner ℂ z (S 1 z)).re = ‖S 1 (v x)‖^2 := by
        rw [PhysicalCap.half law _ 1 zero_le_one]
        unfold z S
        rw [← sg.add_apply _ (by norm_num) _ (by norm_num),add_halves]
      rw [z2]
      exact ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left b (norm_nonneg _)))).trans_eq (by ring)
    have q := Later.cancel (S 1) z (exp_pos _).le cap
    have yz : (inner ℂ z (S 1 z)).re = ‖S 1 (v x)‖^2 := by
      rw [PhysicalCap.half law _ 1 zero_le_one]
      unfold z S
      rw [← sg.add_apply _ (by norm_num) _ (by norm_num),add_halves]
    rw [yz] at q
    rw [y2,val _ _ zero_le_one,PhysicalCap.half law _ _ zero_le_one]
    exact q

#print axioms strict
#print axioms uniform
end LongClock

