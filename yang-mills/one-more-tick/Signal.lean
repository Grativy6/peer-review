import BestProbe

/-!
How much low-energy mass is actually visible in the selected probe?
The a priori inequality for a measured vector requires no gap. The
existence of a uniformly slow centered input is stated explicitly.
-/
open MeasureTheory Set Real Filter YM.PhysicalTime YM.Blocking YM.OperatorForm
open YM.Wilson YM.Mosco YM.SpectralMeasure YM.Transfer ProbeBridge
open scoped InnerProductSpace ComplexOrder NNReal ENNReal Topology
noncomputable section
namespace Signal

theorem plateau (ν : Measure ℝ≥0) [IsFiniteMeasure ν] {a : ℝ} (ha : 0 < a) (E : ℝ≥0) :
    heatPair ν a ≤ exp (-a*E)*ν.real univ + (1-exp (-a*E))*ν.real (Iic E) := by
  let t := exp (-a*E)
  have p : Integrable ((Iic E).indicator (1 : ℝ≥0 → ℝ)) ν :=
    (integrable_const (1:ℝ)).indicator measurableSet_Iic
  have h : heatPair ν a ≤ ∫ x, t + (1-t)*(Iic E).indicator (1 : ℝ≥0 → ℝ) x ∂ν := by
    apply integral_mono (integrable_laplace ν ha.le)
      ((integrable_const t).add (p.const_mul (1-t)))
    intro x
    change exp (-a*x) ≤ t+(1-t)*(Iic E).indicator (1 : ℝ≥0 → ℝ) x
    by_cases hm : x ∈ Iic E
    · rw [indicator_of_mem hm,Pi.one_apply,mul_one,add_sub_cancel]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) x.coe_nonneg)
    · rw [indicator_of_notMem hm,mul_zero,add_zero]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (show (E:ℝ) ≤ x from (lt_of_not_ge hm).le) (by linarith))
  rw [integral_add (integrable_const t) (p.const_mul (1-t)),integral_const,
    integral_const_mul,integral_indicator_one measurableSet_Iic,smul_eq_mul,mul_comm _ t] at h
  exact h

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : V →ₗ.[ℂ] V) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
    (S : V →L[ℂ] V)

theorem measured {a : ℝ} (ha : 0 < a) (step : heatFlow D sa nn a = S)
    (E : ℝ≥0) (p : V) (unit : ‖p‖ = 1) :
    normalizedGap a E*(1-‖window D sa nn E p‖^2) ≤ transferForm a S p := by
  have h := plateau (finiteSpectral D sa nn p) ha E
  have hB := ENNReal.measurable_toNNReal (measurableSet_Iic (a:=E))
  have mass : ‖window D sa nn E p‖^2 = (finiteSpectral D sa nn p).real (Iic E) := by
    rw [window,spectralProject_mass D sa nn hB,finiteSpectral]
    simp only [Measure.real,Measure.map_apply ENNReal.measurable_toNNReal measurableSet_Iic]
  rw [heatPair,finiteSpectral_laplace D sa nn p _ ha.le,step,← mass,
    finiteSpectral_mass,unit,one_pow,mul_one] at h
  have sq : (inner ℂ p p).re = ‖p‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [transferForm,inner_sub_right,Complex.sub_re,sq,unit,one_pow,
    normalizedGap,transferMultiplier,div_mul_eq_mul_div,← neg_mul]
  exact div_le_div_of_nonneg_right (by linarith only [h]) ha.le

theorem select (Ω : V) (L : Submodule ℂ V) {a m C : ℝ}
    (ha : 0 < a) (hm : 0 < m) (sm : a*m ≤ 1/2) (small : a*C ≤ 1/2)
    (phys : VacuumHamiltonian S a Ω D) (step : heatFlow D sa nn a = S)
    (rows : ReadsBand S D Ω L a m)
    (live : ∃ v, inner ℂ Ω v = 0 ∧ ‖v‖ = 1 ∧ transferForm a S v ≤ C) :
    ∃ p, BestProbe.IsBest S Ω L p ∧ ∀ E : ℝ≥0,
      normalizedGap a E * (1-‖window D sa nn E p‖^2) ≤ C + a*m^2/2 := by
  obtain ⟨v,hv,nv,lo⟩ := live
  have sq (w : V) : (inner ℂ w w).re = ‖w‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [transferForm,inner_sub_right,Complex.sub_re,sq,nv,one_pow,div_le_iff₀ ha] at lo
  have b : 1/2 ≤ BestProbe.R S v := by unfold BestProbe.R; linarith only [small,lo]
  have ok : a*m/2 < BestProbe.R S v := by linarith only [sm,b]
  obtain ⟨p,best,hp⟩ := BestProbe.one_probe S Ω L D ha hm phys rows ⟨v,hv,nv,ok⟩
  have cost : (a*m/2)^2 / BestProbe.R S v ≤ a^2*m^2/2 := by
    rw [div_le_iff₀ (by linarith : 0 < BestProbe.R S v)]
    linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg (a*m))]
  have compared := hp v hv nv ok
  unfold BestProbe.R at compared cost
  refine ⟨p,best,fun E => (measured D sa nn S ha step E p best.2.2.1).trans ?_⟩
  rw [transferForm,inner_sub_right,Complex.sub_re,sq,best.2.2.1,one_pow,div_le_iff₀ ha]
  linarith only [lo,cost,compared]

theorem separates {ι : Type*} {l : Filter ι} {a w : ι → ℝ}
    {C E m c : ℝ} (ha : ∀ i, 0 < a i) (az : Tendsto a l (𝓝 0))
    (ep : 0 ≤ E) (h : (1-c)*E > C)
    (cert : ∀ᶠ i in l, normalizedGap (a i) E * (1-w i) ≤ C + a i*m^2/2) :
    ∀ᶠ i in l, c < w i := by
  have lim : Tendsto (fun i => normalizedGap (a i) E*(1-c)-(C+a i*m^2/2)) l
      (𝓝 (E*(1-c)-C)) := by
    simpa using ((necessary_limit az ha E).mul_const (1-c)).sub
      (tendsto_const_nhds (x:=C) |>.add ((az.mul_const (m^2)).div_const 2))
  filter_upwards [cert,lim.eventually (lt_mem_nhds (show 0 < E*(1-c)-C by linarith))]
    with i bd gt
  by_contra! bad
  have non : 0 ≤ normalizedGap (a i) E := by
    unfold normalizedGap transferMultiplier
    exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [ha i]))) (ha i).le
  change 0 < normalizedGap (a i) E*(1-c)-(C+a i*m^2/2) at gt
  linarith only [gt,bd,mul_le_mul_of_nonneg_left bad non]

#print axioms plateau
#print axioms measured
#print axioms select
#print axioms separates
end Signal

