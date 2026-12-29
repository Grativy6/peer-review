import CrossReading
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

variable [SecondCountableTopology X] [LocallyCompactSpace X]
def avg (f : X → X → ℝ) := ∫ x, ∫ y, f x y ∂ν ∂ν

theorem calc_pair {f g j : X → X → ℝ}
    (cf : Continuous (Function.uncurry f)) (cg : Continuous (Function.uncurry g))
    (eq : ∀ x y, j x y = f x y + f y x - 2*g x y) :
    avg ν j = 2*(avg ν f - avg ν g) := by
  have sw : avg ν (fun x y => f y x) = avg ν f :=
    (integral_integral_swap (f:=f)
      (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  have flip : Continuous (Function.uncurry (fun x y => f y x)) :=
    cf.comp continuous_swap
  have c₁ := int ν (symm_avg ν _ cf)
  have c₂ := int ν (symm_avg ν _ flip)
  have c₃ := int ν (symm_avg ν _ cg)
  have sect {k : X → X → ℝ} (ck : Continuous (Function.uncurry k)) (x : X) :
      Integrable (k x) ν := int ν (ck.comp (continuous_const.prodMk continuous_id))
  have rwj (x) : (∫ y, j x y ∂ν) =
      (∫ y, f x y ∂ν) + (∫ y, f y x ∂ν) - 2*(∫ y, g x y ∂ν) := by
    simp_rw [eq]
    have b : Integrable (fun y => f y x) ν := sect flip x
    have e : Integrable (fun y => f x y + f y x) ν := (sect cf x).add b
    rw [integral_sub e ((sect cg x).const_mul _),integral_add (sect cf x) b,integral_const_mul]
  have e : Integrable (fun x => (∫ y, f x y ∂ν) + (∫ y, f y x ∂ν)) ν := c₁.add c₂
  unfold avg at *
  simp_rw [rwj]
  rw [integral_sub e (c₃.const_mul 2),integral_add c₁ c₂,integral_const_mul,sw]
  ring

include kp op rp row in
theorem motion_eq (sym : ∀ x y, star (K x y) = K y x) (F : C(X,ℂ)) :
    motion ν K Ω r F = 2*(‖J (Ω*F)‖^2 -
      (inner ℂ (J (Ω*F)) ((r:ℂ)⁻¹ • T (J (Ω*F)))).re) := by
  let f := fun x y => joint K Ω r x y * ‖F x‖^2
  have c : Continuous (Function.uncurry f) :=
    (jcc K Ω).mul ((F.continuous.comp continuous_fst).norm.pow 2)
  have t : Continuous (Function.uncurry (interaction K Ω r F)) :=
    (jcc K Ω).mul (Complex.continuous_re.comp
      ((F.continuous.comp continuous_fst).inner (𝕜:=ℂ) (F.continuous.comp continuous_snd)))
  have ex : avg ν f = ‖J (Ω*F)‖^2 := by
    rw [avg,weight_norm ν Ω F op]
    apply integral_congr_ae
    filter_upwards with x
    unfold f
    rw [integral_mul_const,marginal ν K Ω rp row]
  rw [← ex,cross ν K Ω kp op]
  let j := fun x y => joint K Ω r x y * ‖F x-F y‖^2
  change avg ν j = 2*(avg ν f - avg ν (interaction K Ω r F))
  apply calc_pair ν c t
  intro x y
  have e : joint K Ω r y x = joint K Ω r x y := by
    unfold joint
    rw [← sym,Complex.star_def,Complex.conj_re]
    ring
  unfold j f interaction
  rw [e,norm_sub_sq (𝕜:=ℂ)]
  change joint K Ω r x y * (‖F x‖^2 - 2*(inner ℂ (F x) (F y)).re + ‖F y‖^2) = _
  ring

#print axioms calc_pair
#print axioms motion_eq
end BothTurns
