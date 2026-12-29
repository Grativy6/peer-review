import PairedRate

/-!
Pay for just one function, formed by averaging normalized probes.
The time integral is a Bochner integral. The spaces of probes and
gradients may differ. All analytic inputs are listed in Data.
-/
open MeasureTheory Set Filter
open scoped InnerProductSpace
noncomputable section
namespace OneFunction

def clock : Measure ℝ := volume.restrict (Ioo 0 1)
instance : IsProbabilityMeasure clock :=
  ⟨by rw [clock,Measure.restrict_apply_univ,Real.volume_Ioo]; norm_num⟩

theorem average_cost {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (D : ℝ → Y) (hD : Integrable D clock)
    (w : ℝ → ℝ) (hw : Integrable w clock)
    (b : ∀ t ∈ Ioo (0:ℝ) 1, 2*‖D t‖^2 ≤ w t) :
    2*‖∫ t, D t ∂clock‖^2 ≤ ∫ t, w t ∂clock := by
  let v := ∫ t, D t ∂clock
  have i : Integrable (fun t => inner ℝ v (D t)) clock := hD.const_inner v
  have u : (∫ t, 4*inner ℝ v (D t)-2*‖v‖^2 ∂clock) ≤ ∫ t, w t ∂clock := by
    apply integral_mono_ae ((i.const_mul _).sub (integrable_const _)) hw
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with t ht
    have h := sq_nonneg ‖v-D t‖
    rw [norm_sub_sq_real] at h
    change 4*inner ℝ v (D t)-2*‖v‖^2 ≤ w t
    linarith only [h,b t ht]
  rw [integral_sub (i.const_mul _) (integrable_const _),integral_const_mul,integral_inner hD,
    integral_const,probReal_univ,one_smul] at u
  change 4*inner ℝ v v - 2*‖v‖^2 ≤ _ at u
  rw [real_inner_self_eq_norm_sq] at u
  change 2*‖v‖^2 ≤ _
  linarith only [u]

def density (A E : ℝ → ℝ) (r t : ℝ) := E t / (A t+r)^2

theorem total {A E : ℝ → ℝ} {β r : ℝ} (hb : 0 < β) (hr : 0 < r)
    (c : ContinuousOn A (Icc 0 1)) (nn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ A t)
    (de : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt A (-(E t/β)) t)
    (i : Integrable (density A E r) clock) :
    (∫ t, density A E r t ∂clock) = β/(A 1+r)-β/(A 0+r) := by
  let f := fun t => β/(A t+r)
  have pos (t) (h : t ∈ Icc (0:ℝ) 1) := add_pos_of_nonneg_of_pos (nn t h) hr
  have cf : ContinuousOn f (Icc 0 1) :=
    continuousOn_const.div (c.add continuousOn_const) (fun t h => (pos t h).ne')
  have slope (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f (density A E r t) t := by
    have w := (hasDerivAt_const t β).div ((de t ht).add_const r)
      (pos t (Ioo_subset_Icc_self ht)).ne'
    convert w using 1
    unfold density
    rw [zero_mul,mul_neg,sub_neg_eq_add,zero_add,mul_div_cancel₀ _ hb.ne']
  have int : IntervalIntegrable (density A E r) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,IntegrableOn,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact i
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cf slope int
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at e
  exact e

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- w is f(X)+f(Y). G and D already include the same normalization.
Poincaré is needed only after integration. -/
structure Data (N r y β C : ℝ) (A E : ℝ → ℝ) (w : X) (G : ℝ → X) (D : ℝ → Y) : Prop where
  mass : 0 ≤ N
  last : 0 ≤ y
  endMoment : r^2 ≤ N*y
  coupling : 0 < β
  static : 0 ≤ C
  cont : ContinuousOn A (Icc 0 1)
  nn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ A t
  left : A 0=N
  right : A 1=y
  dissipation : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt A (-(E t/β)) t
  weight : Integrable (density A E r) clock
  gi : Integrable G clock
  di : Integrable D clock
  norm : ‖w‖^2 = 2*(N+r)
  mixed : ∀ t ∈ Ioo (0:ℝ) 1, inner ℝ w (G t) = 1
  gradient : ∀ t ∈ Ioo (0:ℝ) 1, 2*‖D t‖^2 ≤ density A E r t
  poincare : ‖∫ t, G t ∂clock‖^2 ≤ C * ‖∫ t, D t ∂clock‖^2

variable {N r y β C : ℝ} {A E : ℝ → ℝ} {w : X} {G : ℝ → X} {D : ℝ → Y}

theorem endpoint (s : Data N r y β C A E w G D) (hr : 0 < r) :
    (1+β*C)*(y+r) ≤ β*C*(N+r) := by
  have h := add_pos_of_nonneg_of_pos s.mass hr
  have t := add_pos_of_nonneg_of_pos s.last hr
  have p : inner ℝ w (∫ t, G t ∂clock) = 1 := by
    rw [← integral_inner s.gi]
    apply integral_eq_const
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))]
      with u hu
    exact s.mixed u hu
  have b := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℝ) w (∫ t, G t ∂clock)) 2
  rw [p,norm_one,one_pow,mul_pow,s.norm] at b
  have k := average_cost D s.di _ s.weight s.gradient
  rw [total s.coupling hr s.cont s.nn s.dissipation s.weight,s.left,s.right] at k
  have bound : 1 ≤ (N+r)*C*(β/(y+r)-β/(N+r)) := by
    apply b.trans
    apply (mul_le_mul_of_nonneg_left s.poincare (by positivity : 0 ≤ 2*(N+r))).trans
    have d := mul_le_mul_of_nonneg_left k (mul_nonneg h.le s.static)
    linarith only [d]
  rw [mul_sub,mul_comm (N+r) C,mul_assoc C (N+r) (β/(N+r)),mul_div_cancel₀ _ h.ne',
      ← mul_div_assoc,le_sub_iff_add_le,le_div_iff₀ t] at bound
  linarith only [bound]

theorem sharp (s : Data N r y β C A E w G D) :
    r ≤ β*C/(1+β*C)*N := by
  have b := mul_nonneg s.coupling.le s.static
  have h := s.mass
  by_cases hr : 0 < r
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < N+r by positivity)
    have u := mul_le_mul_of_nonneg_left (endpoint s hr) h
    have m := mul_le_mul_of_nonneg_left s.endMoment (show 0 ≤ 1+β*C by positivity)
    linarith only [u,m]
  · exact (le_of_not_gt hr).trans (by positivity)

#print axioms average_cost
#print axioms total
#print axioms endpoint
#print axioms sharp
end OneFunction

