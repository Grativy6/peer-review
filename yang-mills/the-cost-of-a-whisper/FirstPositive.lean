import SampledThreshold
import SupportLog
/-!
One positive physical time is enough to detect a nonzero continuum
vector. This is a statement about survival, not a lower spectral bound.
The connected-value and vacuum conventions are those of the release.
-/
open YM.PhysicalTime YM.OperatorForm YM.Mosco YM.Wilson
open scoped InnerProductSpace
noncomputable section
namespace FirstPositive
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem heat_pos (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
    (v : H) (nz : v ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    0 < (inner ℂ v (heatFlow D sa nn t v)).re := by
  obtain ⟨law,gen⟩ := heat_laws D sa nn
  have half : 0 ≤ t/2 := by positivity
  have inj := selfAdjoint_semigroup_injective law D sa gen half
  have hit : heatFlow D sa nn (t/2) v ≠ 0 := by
    intro h
    exact nz (inj (h.trans (map_zero _).symm))
  have add := law.add_apply (t/2) half (t/2) half v
  rw [add_halves] at add
  have sqr (w : H) : (inner ℂ w w).re = ‖w‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) w).symm
  rw [add,← symmetric_of_generator law D sa gen _ half,sqr]
  exact sq_pos_of_pos (norm_pos_iff.mpr hit)

variable {X : Type*} [AddCommGroup X] [Module ℂ X]
    (p : PositiveForm X) (L : ℝ → X →ₗ[ℂ] X) (o : X)

theorem connected (D : p.Space →ₗ.[ℂ] p.Space) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
    (unit : p.q o o = 1) (ker : D.ker = ℂ ∙ p.insert o)
    (act : ∀ t, 0 ≤ t → ∀ y, heatFlow D sa nn t (p.insert y) = p.insert (L t y))
    (x : X) (nonzero : 0 < p.connectedValue L o x 0)
    (t : ℝ) (ht : 0 ≤ t) : 0 < p.connectedValue L o x t := by
  let Ω := p.insert o
  let v := p.insert x - kernelProjection D sa (p.insert x)
  have rank : kernelProjection D sa = InnerProductSpace.rankOne ℂ Ω Ω :=
    YM.Doob.rank_one_projection Ω (p.insert_unit o unit) D sa ker
  obtain ⟨law,gen⟩ := heat_laws D sa nn
  have eq (s : ℝ) (hs : 0 ≤ s) :
      p.connectedValue L o x s = (inner ℂ v (heatFlow D sa nn s v)).re := by
    unfold v
    rw [← centered_time_matrix law D sa gen Ω rank _ _ _ hs,act _ hs]
    simp only [Ω,p.inner_insert,PositiveForm.connectedValue]
  have hv : v ≠ 0 := by
    intro h
    rw [eq 0 le_rfl,h,inner_zero_left,Complex.zero_re] at nonzero
    exact (lt_irrefl _ nonzero)
  rw [eq t ht]
  exact heat_pos D sa nn v hv t ht

#print axioms heat_pos
#print axioms connected
end FirstPositive

