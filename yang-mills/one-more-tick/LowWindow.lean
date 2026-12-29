import TorusProbes
import MatchedLowMass

/-!
Capture an entire bounded energy band, using the release's actual projection.
The bound includes the vacuum. Requiring the test vector to be centered
excludes it without changing the estimate.
-/
open MeasureTheory Module YM.Blocking YM.PhysicalTime YM.OperatorForm YM.Transfer
open YM.Mosco YM.SpectralMeasure YM.Wilson Set
open scoped InnerProductSpace ComplexOrder NNReal ENNReal Topology
noncomputable section
namespace ProbeBridge
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : V →ₗ.[ℂ] V) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)

def window (E : ℝ≥0) : V →L[ℂ] V :=
  spectralProject D sa nn (ENNReal.toNNReal ⁻¹' Iic E)

theorem window_control {a : ℝ} (ha : 0 < a) (E : ℝ≥0) (y : V) :
    ‖window D sa nn E y‖ ≤ Real.exp (a*(E:ℝ)) * ‖heatFlow D sa nn a y‖ := by
  have hB := ENNReal.measurable_toNNReal (measurableSet_Iic (a:=E))
  have mass : ‖window D sa nn E y‖^2 = (finiteSpectral D sa nn y).real (Iic E) := by
    rw [window,spectralProject_mass D sa nn hB,finiteSpectral]
    simp only [Measure.real,Measure.map_apply ENNReal.measurable_toNNReal measurableSet_Iic]
  have s := closed_mass_le_heatPair (finiteSpectral D sa nn y) (add_nonneg ha.le ha.le) E
  have h := (heat_laws D sa nn)
  have sym := symmetric_of_generator h.1 D sa h.2 a ha.le y (heatFlow D sa nn a y)
  have norm : (inner ℂ (heatFlow D sa nn a y) (heatFlow D sa nn a y)).re =
      ‖heatFlow D sa nn a y‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [heatPair,finiteSpectral_laplace D sa nn y _ (add_nonneg ha.le ha.le),
    h.1.add_apply a ha.le a ha.le,← sym,norm, add_mul, Real.exp_add] at s
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mass,mul_pow,sq (Real.exp _)]
  exact s

/-- The error of projecting a vector supported on [0,E]. -/
theorem whole_band {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (L : Submodule ℂ V) [FiniteDimensional ℂ L]
    (tail : ∀ y ∈ Lᗮ, ‖heatFlow D sa nn a y‖ ≤ ε * ‖y‖)
    (E : ℝ≥0) (v : V) (in_band : window D sa nn E v = v) :
    ‖v-L.starProjection v‖ ≤ Real.exp (a*(E:ℝ)) * ε * ‖v‖ := by
  let y := v-L.starProjection v
  have ym : y ∈ Lᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have orth := Submodule.inner_right_of_mem_orthogonal (L.starProjection_apply_mem v) ym
  have hB := ENNReal.measurable_toNNReal (measurableSet_Iic (a:=E))
  have sym : inner ℂ (window D sa nn E v) y = inner ℂ v (window D sa nn E y) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (spectralProject_selfAdjoint D sa nn hB) v y
  have e : inner ℂ v y = inner ℂ y y := by
    have e' : inner ℂ y y = inner ℂ v y - inner ℂ (L.starProjection v) y :=
      inner_sub_left _ _ _
    rw [e',orth,sub_zero]
  have c := (window_control D sa nn ha E y).trans
    (mul_le_mul_of_nonneg_left (tail y ym) (Real.exp_pos _).le)
  have b := (Complex.re_le_norm (inner ℂ v (window D sa nn E y))).trans
    ((norm_inner_le_norm v (window D sa nn E y)).trans (mul_le_mul_of_nonneg_left c (norm_nonneg v)))
  have sqr : (inner ℂ y y).re = ‖y‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
  rw [← sym,in_band,e,sqr] at b
  change ‖y‖ ≤ _
  by_cases h : ‖y‖ = 0
  · rw [h]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg y) (Ne.symm h))
  linarith only [b]

/-- The whole operator estimate in the same scope as the torus result. -/
theorem from_readout (S : V →L[ℂ] V) (Ω : V) (L : Submodule ℂ V)
    {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (step : heatFlow D sa nn a = S)
    (read : ReadsBand S D Ω L a m) :
    ∃ _ : FiniteDimensional ℂ L, ∀ E v, window D sa nn E v = v →
      ‖v-L.starProjection v‖ ≤ Real.exp (a*(E:ℝ)) * (a*m/2) * ‖v‖ := by
  obtain ⟨_,fd,tail,_⟩ := read
  rw [← step] at tail
  exact ⟨fd,whole_band D sa nn ha (by positivity : 0 ≤ a*m/2) L tail⟩

#print axioms window_control
#print axioms whole_band
#print axioms from_readout
end ProbeBridge

