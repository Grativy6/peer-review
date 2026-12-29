import SpatialReply

open MeasureTheory YM.Wilson
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace BothTurns
set_option maxHeartbeats 1200000
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
variable (K : C(X,C(X,ℂ))) (Ω : C(X,ℂ)) {r : ℝ}
    (kp : ∀ x y, 0 < K x y) (op : ∀ x, 0 < Ω x) (rp : 0 < r)
    (row : ∀ x, (∫ y, (K x y).re*(Ω y).re ∂ν) = r*(Ω x).re)
local notation "J" => ContinuousMap.toLp 2 ν ℂ
local notation "T" => kernelOperator ν K

theorem weight_norm (F : C(X,ℂ)) (ho : ∀ x, 0 < Ω x) :
    ‖J (Ω*F)‖^2 = ∫ x, weight Ω x * ‖F x‖^2 ∂ν := by
  rw [continuous_L2_norm_sq]
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousMap.mul_apply,norm_mul,mul_pow,weight]
  have e : ((Ω x).re:ℂ) = Ω x := Complex.ext rfl (Complex.pos_iff.mp (ho x)).2
  rw [← e,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

theorem unit_weight (ho : ∀ x, 0 < Ω x) (unit : ‖J Ω‖=1) :
    (∫ x, weight Ω x ∂ν) = 1 := by
  simpa [unit] using (weight_norm ν Ω 1 ho).symm

variable [SecondCountableTopology X] [LocallyCompactSpace X]
theorem symm_avg (f : X → X → ℝ) (c : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y, f x y ∂ν) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ:=ν) c isCompact_univ

omit [SecondCountableTopology X] [LocallyCompactSpace X] in
theorem replace_kernel (f : C(X,ℂ)) :
    inner ℂ (J f) (T (J f)) =
      ∫ x, ∫ y, K x y * (star (f x) * f y) ∂ν ∂ν := by
  rw [kernel_inner_double]
  have e := ContinuousMap.coeFn_toLp ν (p:=2) (𝕜:=ℂ) f
  apply integral_congr_ae
  filter_upwards [e] with x hx
  apply integral_congr_ae
  filter_upwards [e] with y hy
  rw [hx,hy]

def interaction (r : ℝ) (F : C(X,ℂ)) (x y : X) :=
  joint K Ω r x y * (inner ℂ (F x) (F y)).re

include kp op in
theorem cross (F : C(X,ℂ)) :
    (inner ℂ (J (Ω*F)) ((r:ℂ)⁻¹ • T (J (Ω*F)))).re =
      ∫ x, ∫ y, interaction K Ω r F x y ∂ν ∂ν := by
  let f := Ω*F
  let c := fun x y => K x y * (star (f x) * f y)
  have hc : Continuous (Function.uncurry c) := by
    have u : Continuous (fun w : X × X => K w.1 w.2) :=
      (K.continuous.comp continuous_fst).eval continuous_snd
    exact u.mul ((f.continuous.comp continuous_fst).star.mul (f.continuous.comp continuous_snd))
  have i : Integrable (fun x => ∫ y, c x y ∂ν) ν :=
    (hc.integrable_of_hasCompactSupport (μ:=ν.prod ν)
      (HasCompactSupport.of_compactSpace _)).integral_prod_left
  rw [inner_smul_right,replace_kernel,← Complex.ofReal_inv,Complex.re_ofReal_mul]
  change r⁻¹ * RCLike.re (∫ x, ∫ y, c x y ∂ν ∂ν) = _
  rw [← integral_re i,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have cc : Continuous (c x) :=
    (K x).continuous.mul (continuous_const.mul f.continuous)
  rw [← integral_re (cc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have real (z : ℂ) (hz : 0 < z) : (z.re:ℂ) = z := Complex.ext rfl (Complex.pos_iff.mp hz).2
  have eq : c x y = ((K x y).re * (Ω x).re * (Ω y).re : ℝ) *
      (inner ℂ (F x) (F y)) := by
    change K x y * (star (Ω x * F x) * (Ω y * F y)) = _ * (F y * star (F x))
    rw [Complex.ofReal_mul,Complex.ofReal_mul,real _ (kp x y),real _ (op x),
      real _ (op y),star_mul,← real _ (op x),Complex.star_def,Complex.conj_ofReal]
    ring
  change r⁻¹ * (c x y).re = _
  rw [eq,Complex.re_ofReal_mul,interaction,joint]
  ring

#print axioms weight_norm
#print axioms unit_weight
#print axioms symm_avg
#print axioms replace_kernel
#print axioms cross
end BothTurns
