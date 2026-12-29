import CheegerCuts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! A genuine lower bound on all cuts, and on the full single-slice form.
Use the revised paper's actual real-valued cut and jump quotients.
For a trivial test population its real-valued convention returns zero. -/
open MeasureTheory Set YM.Variance YM.Coercivity
open scoped ENNReal
noncomputable section
namespace CoarseCuts
variable {X : Type*} [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]
  {J : Measure (X × X)} [IsProbabilityMeasure J]
  {c : ℝ}

def Lower (μ : Measure X) (J : Measure (X × X)) (c : ℝ) :=
  ENNReal.ofReal c • (μ.prod μ) ≤ J

theorem cut (hc : 0 ≤ c) (dom : Lower μ J c) {B : Set X} (hb : MeasurableSet B) :
    c*μ.real B*(1-μ.real B) ≤ J.real (B ×ˢ Bᶜ) := by
  have t := ENNReal.toReal_mono (measure_ne_top J (B ×ˢ Bᶜ))
    (Measure.le_iff.mp dom _ (hb.prod hb.compl))
  rw [smul_apply,smul_eq_mul,Measure.prod_prod,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at t
  change c*(μ.real B*μ.real Bᶜ) ≤ _ at t
  rwa [probReal_compl_eq_one_sub hb,← mul_assoc] at t

theorem all_cuts (hc : 0 ≤ c) (dom : Lower μ J c)
    {B : Set X} (hb : MeasurableSet B) (small : μ.real B ≤ 1/2) :
    c/2*μ.real B ≤ J.real (B ×ˢ Bᶜ) := by
  have u := cut hc dom hb
  linarith only [u,mul_nonneg (mul_nonneg hc (measureReal_nonneg (μ:=μ) (s:=B)))
    (sub_nonneg.mpr small)]

theorem phi (hc : 0 ≤ c) (dom : Lower μ J c) (ex : (cutRatios μ J).Nonempty) :
    c/2 ≤ conductance μ J := by
  apply le_csInf ex
  rintro _ ⟨B,h,pos,small,rfl⟩
  exact (le_div_iff₀ pos).mpr (all_cuts hc dom h small)

theorem independent (f : X → ℝ) (hf : MemLp f 2 μ)
    (hi : Integrable (fun p : X × X => (f p.1-f p.2)^2) (μ.prod μ)) :
    jumpForm (μ.prod μ) f = variance μ f := by
  have inner (x : X) : (∫ y, (f x-f y)^2 ∂μ) =
      variance μ f + ‖f x - ∫ y, f y ∂μ‖^2 := by
    have t := shifted_moment hf (f x)
    rw [variance_eq hf]
    calc
      _ = ∫ y, ‖f y-f x‖^2 ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          change (f x - f y)^2 = ‖f y - f x‖^2
          rw [norm_sub_rev,Real.norm_eq_abs,sq_abs]
      _ = _ := t
  have f2 : Integrable (fun x => ‖f x - ∫ y, f y ∂μ‖^2) μ := by
    have t : MemLp (fun x => f x - ∫ y, f y ∂μ) 2 μ :=
      hf.sub (memLp_const _)
    exact (memLp_two_iff_integrable_sq_norm t.aestronglyMeasurable).mp t
  unfold jumpForm
  rw [integral_prod _ hi]
  simp_rw [inner]
  rw [integral_add (integrable_const _) f2,integral_const]
  simp only [probReal_univ,one_smul]
  unfold variance
  ring

omit [IsProbabilityMeasure J] in
theorem form (hc : 0 < c) (dom : Lower μ J c)
    (f : X → ℝ) (hf : MemLp f 2 μ)
    (hi : Integrable (fun p : X × X => (f p.1-f p.2)^2) J) :
    c*variance μ f ≤ jumpForm J f := by
  have t := hi.mono_measure dom
  have hin := (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr hc)
    ENNReal.ofReal_ne_top).mp t
  have a := integral_mono_measure dom
    (Filter.Eventually.of_forall (fun p : X × X => sq_nonneg (f p.1-f p.2))) hi
  rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul] at a
  rw [← independent f hf hin]
  unfold jumpForm
  linarith only [a]

omit [IsProbabilityMeasure J] in
theorem all_directions (hc : 0 < c) (dom : Lower μ J c)
    (ex : (jumpRatios μ J).Nonempty) : c ≤ poincare μ J := by
  apply le_csInf ex
  rintro _ ⟨f,hf,pos,hi,rfl⟩
  exact (le_div_iff₀ pos).mpr (form hc dom f hf hi)

#print axioms cut
#print axioms all_cuts
#print axioms phi
#print axioms independent
#print axioms form
#print axioms all_directions
end CoarseCuts

