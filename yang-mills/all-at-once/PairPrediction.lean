import ThreeSlices
/-! Ground transform with two different inputs. -/
open MeasureTheory YM.Wilson BothTurns
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace AllAtOnce
set_option maxHeartbeats 1800000
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (ν : Measure X) [IsProbabilityMeasure ν]
    (K : C(X,C(X,ℂ))) (Ω : C(X,ℂ)) {r : ℝ}
    (kp : ∀ x y, 0 < K x y) (op : ∀ x, 0 < Ω x) (rp : 0 < r)
    (eig : ∀ x, (∫ y, (K x y).re*(Ω y).re ∂ν) = r*(Ω x).re)
local notation "J" => ContinuousMap.toLp 2 ν ℂ
local notation "T" => kernelOperator ν K

variable (sym : ∀ x y, star (K x y) = K y x)
local notation "M" => ν.prod ν

include kp op in
theorem pairing (F G : C(X,ℂ)) :
    (inner ℂ (J (Ω*F)) ((r:ℂ)⁻¹ • T (J (Ω*G)))).re =
      ∫ w : X × X, joint K Ω r w.1 w.2 * (inner ℂ (F w.1) (G w.2)).re ∂M := by
  let f := Ω*F
  let g := Ω*G
  let a := fun w : X × X => K w.1 w.2 * (star (f w.1) * g w.2)
  have ca : Continuous a := by
    have k : Continuous (fun w : X × X => K w.1 w.2) :=
      (K.continuous.comp continuous_fst).eval continuous_snd
    exact k.mul ((f.continuous.comp continuous_fst).star.mul (g.continuous.comp continuous_snd))
  have ia : Integrable a M := ca.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq : inner ℂ (J f) (T (J g)) = ∫ w, a w ∂M := by
    rw [kernel_inner_double,integral_prod _ ia]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp ν (p:=2) (𝕜:=ℂ) f] with x hx
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp ν (p:=2) (𝕜:=ℂ) g] with y hy
    rw [hx,hy]
  rw [inner_smul_right,eq,← Complex.ofReal_inv,Complex.re_ofReal_mul]
  change r⁻¹ * RCLike.re (∫ w, a w ∂M) = _
  rw [← integral_re ia,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  have real (z : ℂ) (hz : 0 < z) : (z.re:ℂ) = z := Complex.ext rfl (Complex.pos_iff.mp hz).2
  have e : a w = ((K w.1 w.2).re * (Ω w.1).re * (Ω w.2).re : ℝ) *
      (inner ℂ (F w.1) (G w.2)) := by
    change K w.1 w.2 * (star (Ω w.1 * F w.1) * (Ω w.2 * G w.2)) =
      _ * (G w.2 * star (F w.1))
    rw [Complex.ofReal_mul,Complex.ofReal_mul,real _ (kp _ _),real _ (op _),real _ (op _),
      star_mul,← real _ (op w.1),Complex.star_def,Complex.conj_ofReal]
    ring
  rw [RCLike.re_to_complex,e,Complex.re_ofReal_mul,joint]
  ring

include rp eig op in
theorem left_mass (F : C(X,ℂ)) :
    (∫ w : X × X, joint K Ω r w.1 w.2 * ‖F w.1‖^2 ∂M) = ‖J (Ω*F)‖^2 := by
  have h : Continuous (fun w : X × X => joint K Ω r w.1 w.2 * ‖F w.1‖^2) :=
    (jcc K Ω).mul ((F.continuous.comp continuous_fst).norm.pow 2)
  rw [integral_prod _ (int _ h),weight_norm ν Ω F op]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_mul_const,marginal ν K Ω rp eig]

include rp eig op sym in
theorem right_mass (G : C(X,ℂ)) :
    (∫ w : X × X, joint K Ω r w.1 w.2 * ‖G w.2‖^2 ∂M) = ‖J (Ω*G)‖^2 := by
  have h : Continuous (fun w : X × X => joint K Ω r w.1 w.2 * ‖G w.2‖^2) :=
    (jcc K Ω).mul ((G.continuous.comp continuous_snd).norm.pow 2)
  rw [integral_prod_symm _ (int _ h),weight_norm ν Ω G op]
  apply integral_congr_ae
  filter_upwards with y
  have e (x : X) : joint K Ω r x y = joint K Ω r y x := by
    rw [joint,joint,← sym,Complex.star_def,Complex.conj_re]
    ring
  simp_rw [e]
  rw [integral_mul_const,marginal ν K Ω rp eig]

include rp eig op sym kp in
theorem prediction (F G : C(X,ℂ)) :
    (∫ w : trip X, density K Ω r w * ‖F w.1-G w.2.1‖^2 ∂triple ν) =
    ‖J (Ω*F)‖^2 + ‖J (Ω*G)‖^2 -
      2*(inner ℂ (J (Ω*F)) ((r:ℂ)⁻¹ • T (J (Ω*G)))).re := by
  let l := fun w : X × X => joint K Ω r w.1 w.2 * ‖F w.1‖^2
  let b := fun w : X × X => joint K Ω r w.1 w.2 * ‖G w.2‖^2
  let c := fun w : X × X => joint K Ω r w.1 w.2 * (inner ℂ (F w.1) (G w.2)).re
  have f := F.continuous.comp (continuous_fst (Y:=X))
  have g := G.continuous.comp (continuous_snd (X:=X))
  have il : Integrable l M := int _ ((jcc K Ω).mul (f.norm.pow 2))
  have ib : Integrable b M := int _ ((jcc K Ω).mul (g.norm.pow 2))
  have ic : Integrable c M := int _ ((jcc K Ω).mul (Complex.continuous_re.comp (f.inner (𝕜:=ℂ) g)))
  have sum : Integrable (fun w => l w + b w) M := il.add ib
  rw [pair_average ν K Ω rp eig (fun x y => ‖F x-G y‖^2) (by unfold Function.uncurry; fun_prop),
    ← left_mass ν K Ω op rp eig F,← right_mass ν K Ω op rp eig sym G,pairing ν K Ω kp op]
  change _ = (∫ w, l w ∂M)+(∫ w, b w ∂M)-2*(∫ w, c w ∂M)
  have diff : Integrable (fun w => l w + b w - 2 * c w) M := sum.sub (ic.const_mul 2)
  rw [← integral_add il ib,← integral_const_mul,← integral_sub sum (ic.const_mul _),
    integral_prod _ diff]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex]
  simp only [l,b,c]
  ring

#print axioms pairing
#print axioms left_mass
#print axioms right_mass
#print axioms prediction
end AllAtOnce
