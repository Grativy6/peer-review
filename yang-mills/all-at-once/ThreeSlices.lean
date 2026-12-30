import Parallel
import WilsonReply
/-! The middle slice is coordinate one, the two neighboring slices
are the remaining coordinates. The vacuum appears only at the ends. -/
open MeasureTheory YM.Wilson BothTurns
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace AllAtOnce
set_option maxHeartbeats 1800000
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (ν : Measure X) [IsProbabilityMeasure ν]
    (K : C(X,C(X,ℂ))) (Ω : C(X,ℂ)) {r : ℝ}
    (kp : ∀ x y, 0 < K x y) (op : ∀ x, 0 < Ω x) (rp : 0 < r)
    (eig : ∀ x, (∫ y, (K x y).re*(Ω y).re ∂ν) = r*(Ω x).re)
local notation "J" => ContinuousMap.toLp 2 ν ℂ
local notation "T" => kernelOperator ν K

abbrev trip (X : Type*) := X × X × X
abbrev triple := ν.prod (ν.prod ν)
def wing (r : ℝ) (x y : X) := (K x y).re * (Ω y).re / r
def density (r : ℝ) (z : trip X) :=
  wing K Ω r z.1 z.2.1 * wing K Ω r z.1 z.2.2

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem continuous_density : Continuous (density K Ω r) := by
  have a : Continuous (fun z : trip X => K z.1 z.2.1) :=
    (K.continuous.comp continuous_fst).eval continuous_snd.fst
  have b : Continuous (fun z : trip X => K z.1 z.2.2) :=
    (K.continuous.comp continuous_fst).eval continuous_snd.snd
  unfold density wing
  fun_prop

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
include kp op rp in
theorem positive_density (z : trip X) : 0 < density K Ω r z := by
  have h (x y : X) : 0 < wing K Ω r x y :=
    div_pos (mul_pos (Complex.pos_iff.mp (kp _ _)).1 (Complex.pos_iff.mp (op _)).1) rp
  exact mul_pos (h _ _) (h _ _)

omit [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]
    [IsProbabilityMeasure ν] in
include rp eig in
theorem wing_mass (x : X) : (∫ y, wing K Ω r x y ∂ν) = (Ω x).re := by
  unfold wing
  rw [integral_div,eig,mul_div_cancel_left₀ _ rp.ne']

include eig rp in
theorem pair_average (g : X → X → ℝ) (cg : Continuous (Function.uncurry g)) :
    (∫ z : trip X, density K Ω r z * g z.1 z.2.1 ∂triple ν) =
    ∫ x, ∫ y, joint K Ω r x y * g x y ∂ν ∂ν := by
  have a : Continuous (fun z : trip X => density K Ω r z*g z.1 z.2.1) :=
    (continuous_density K Ω).mul (cg.comp (continuous_fst.prodMk continuous_snd.fst))
  rw [integral_prod _ (int _ a)]
  apply integral_congr_ae
  filter_upwards with x
  have b : Continuous (fun z : X × X => density K Ω r (x,z)*g x z.1) :=
    a.comp (continuous_const.prodMk continuous_id)
  rw [integral_prod _ (int _ b)]
  apply integral_congr_ae
  filter_upwards with y
  change (∫ w, wing K Ω r x y * wing K Ω r x w * g x y ∂ν) = _
  rw [integral_mul_const,integral_const_mul,wing_mass ν K Ω rp eig]
  unfold joint wing
  ring

include eig rp in
theorem center_average (g : X → ℝ) (cg : Continuous g) :
    (∫ z : trip X, density K Ω r z * g z.1 ∂triple ν) =
      ∫ x, weight Ω x * g x ∂ν := by
  rw [pair_average ν K Ω rp eig (fun x _ => g x) (cg.comp continuous_fst)]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_mul_const,marginal ν K Ω rp eig]

include eig rp op in
theorem probability (unit : ‖J Ω‖=1) : (∫ z, density K Ω r z ∂triple ν) = 1 := by
  simpa only [mul_one,unit_weight ν Ω op unit] using
    center_average ν K Ω rp eig (fun _ => 1) continuous_const

#print axioms continuous_density
#print axioms positive_density
#print axioms wing_mass
#print axioms pair_average
#print axioms center_average
#print axioms probability
end AllAtOnce
