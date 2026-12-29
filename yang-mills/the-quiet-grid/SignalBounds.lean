import JointMix
import Price

open Real MeasureTheory Finset
noncomputable section
namespace SignalBounds
variable {X Y I : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
  [Fintype I] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
  (μ : Measure Y) [IsProbabilityMeasure μ]

def law (p : I → Y × X → ℝ) (z : Y × (I → X)) := ∏ i, p i (z.1,z.2 i)

/-- The full, nonlinear readout. No independence of the environments. -/
theorem all_readouts (p : I → Y × X → ℝ)
    (cp : ∀ i, Continuous (p i)) (pos : ∀ i z, 0 < p i z)
    (unit : ∀ i y, (∫ x, p i (y,x) ∂ν) = 1)
    {η : ℝ} (h0 : 0 ≤ η) (hu : η ≤ 1)
    (close : ∀ i z, |p i z - 1| ≤ η)
    (f : (I → X) → ℝ) (cf : Continuous f) (g : Y → ℝ) (cg : Continuous g)
    (nf : (∫ z, law p z*(f z.2)^2 ∂μ.prod (Measure.pi (fun _ : I => ν))) = 1)
    (ng : (∫ y, g y ∂μ) = 0) :
    (∫ z, law p z*(g z.1*f z.2) ∂μ.prod (Measure.pi (fun _ : I => ν)))^2 ≤
      (Fintype.card I : ℝ)*η^2*(∫ y, (g y)^2 ∂μ) := by
  have cp' : Continuous (law p) := by
    unfold law
    exact continuous_finsetProd _ fun i _ => (cp i).comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have pos' (z : Y × (I → X)) : 0 < law p z :=
    Finset.prod_pos fun i _ => pos i _
  have u (y : Y) : (∫ x, law p (y,x) ∂Measure.pi (fun _ : I => ν)) = 1 := by
    unfold law
    rw [integral_fintype_prod_eq_prod (fun i x => p i (y,x))]
    simp [unit]
  have b := JointMix.budget h0 hu (Fintype.card I)
  have k (y : Y) : (1-η^2)^(Fintype.card I) *
      (∫ x, (law p (y,x))⁻¹ ∂Measure.pi (fun _ : I => ν)) ≤ 1 := by
    apply JointMix.joint ν (fun i x => p i (y,x)) _ (fun i x => pos i (y,x))
      (fun i => unit i y) h0 hu (fun i x => close i (y,x))
    exact fun i => (cp i).comp (continuous_const.prodMk continuous_id)
  exact (JointMix.correlation _ μ _ cp' pos' u _ b.1 k f cf g cg nf ng).trans
    (mul_le_mul_of_nonneg_right b.2 (integral_nonneg fun _ => sq_nonneg _))

theorem threshold {β a m : ℝ} {r n J : ℕ}
    (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) (hj : 0 < J)
    (size : 4+16*(n:ℝ)^2*(6*β+log (4*√(J:ℝ)/(a*m))) ≤ r) :
    √(J:ℝ)*Price.deviation β r n ≤ a*m/4 := by
  have np : (0:ℝ) < n := by positivity
  have t : 6*β-((r:ℝ)-4)*OrbitMix.rate n ≤ -log (4*√(J:ℝ)/(a*m)) := by
    unfold OrbitMix.rate
    rw [mul_one_div,sub_le_comm,le_div_iff₀ (by positivity : 0 < 16*(n:ℝ)^2)]
    linarith only [size]
  have b := Real.exp_le_exp.mpr t
  rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 4*√(J:ℝ)/(a*m))] at b
  unfold Price.deviation
  exact (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ √(J:ℝ))).trans
    (by right; field_simp)

theorem rare {p joint d : ℝ} (hp : 0 ≤ p) (hm : p ≤ 1/2) (hd : d ≤ 1/8)
    (cor : joint-p^2 ≤ d*(p*(1-p))) : 7/16*p ≤ p-joint := by
  have i : 0 ≤ p*(1-p) := mul_nonneg hp (by linarith)
  linarith only [cor,mul_le_mul_of_nonneg_right hd i,mul_le_mul_of_nonneg_left hm hp]

#print axioms all_readouts
#print axioms threshold
#print axioms rare
end SignalBounds

