import Price
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Real
noncomputable section
namespace RingTime
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  (E : X → ℝ) (p : ∀ x, 0 ≤ E x) (me : Measurable E) (ex : Integrable (fun x => exp (E x)) μ)

def ret (s : ℝ) := ∫ x, exp (-s * E x) ∂μ

include p me in
theorem intStep (s : ℝ) (h : 0 ≤ s) :
    Integrable (fun x => exp (-s * E x)) μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono'
  · exact (measurable_const.mul me).exp.aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (p x))

include p me ex in
omit [IsProbabilityMeasure μ] in
theorem intEnergy : Integrable E μ := by
  apply ex.mono' me.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (p x)]
  linarith only [add_one_le_exp (E x)]

include p me ex in
theorem mean (U : ℝ) (h : (∫ x, exp (E x) ∂μ) ≤ exp U) : (∫ x, E x ∂μ) ≤ U := by
  have ie := intEnergy μ E p me ex
  have a := ((integrable_const (μ:=μ) (1:ℝ)).add ie).sub (integrable_const U)
  have c := (integral_mono (a.const_mul (exp U)) ex (fun x => Perimeter.tangent (E x) U)).trans h
  simp only [Pi.add_apply, Pi.sub_apply] at c
  have i : Integrable (fun x => 1 + E x) μ := (integrable_const _).add ie
  rw [integral_const_mul, integral_sub i
    (integrable_const _),integral_add (integrable_const _) ie] at c
  simp only [integral_const,probReal_univ,one_smul] at c
  nlinarith only [c,exp_pos U]

include p me ex in
theorem lower (U s : ℝ) (hs : 0 ≤ s)
    (hp : (∫ x, exp (E x) ∂μ) ≤ exp U) :
    exp (-s*U) ≤ ret μ E s := by
  have ie := (intEnergy μ E p me ex).const_mul (-s)
  have a := ((integrable_const (μ:=μ) (1:ℝ)).add ie).sub (integrable_const (-s*U))
  have c := integral_mono (a.const_mul (exp (-s*U))) (intStep μ E p me s hs)
    (fun x => Perimeter.tangent (-s*E x) (-s*U))
  simp only [Pi.add_apply, Pi.sub_apply] at c
  have i : Integrable (fun x => 1 + -s*E x) μ := (integrable_const _).add ie
  rw [integral_const_mul, integral_sub i (integrable_const _),
    integral_add (integrable_const _) ie] at c
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul] at c
  apply le_trans _ c
  have lo := mul_le_mul_of_nonpos_left (mean μ E p me ex U hp) (neg_nonpos.mpr hs)
  nlinarith only [mul_le_mul_of_nonneg_left lo (exp_pos (-s*U)).le]

include p me in
theorem upper (B s : ℝ) (hs : 0 ≤ s) (small : s ≤ 2)
    (hm : ret μ E 2 ≤ exp (-(2:ℝ)*B)) :
    ret μ E s ≤ exp (-s*B) := by
  let α := s/2
  let t := -(2:ℝ)*B
  let a := (1-α)*exp (α*t)
  let b := α*exp ((α-1)*t)
  have ax (x : X) : exp (-s*E x) ≤ a + b*exp (-(2:ℝ)*E x) := by
    rw [show -s*E x = α*(-2*E x) by unfold α; ring]
    exact Perimeter.concave _ t α (by unfold α;linarith) (by unfold α;linarith)
  have i := (intStep μ E p me 2 (by norm_num)).const_mul b
  have c := integral_mono (intStep μ E p me s hs) ((integrable_const a).add i) ax
  simp only [Pi.add_apply] at c
  rw [integral_add (integrable_const a) i,integral_const,probReal_univ,one_smul,integral_const_mul] at c
  apply le_trans c
  have pb : 0 ≤ b := by unfold b α;positivity
  apply le_trans (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hm pb))
  change a+b*exp t ≤ _
  unfold b a
  rw [mul_assoc α, ← exp_add,show (α-1)*t+t=α*t by ring,
    show α*t= -s*B by unfold α t;ring]
  exact le_of_eq (by ring)

#print axioms intStep
#print axioms intEnergy
#print axioms mean
#print axioms lower
#print axioms upper
end RingTime
