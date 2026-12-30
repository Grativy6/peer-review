import PairPrediction
/-! The witness reads the central configuration alone. Predicting it
from a neighboring time slice leaves room for all the link tests. -/
open MeasureTheory YM.Wilson BothTurns
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace AllAtOnce
set_option maxHeartbeats 380000
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (ν : Measure X) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (K : C(X,C(X,ℂ))) (Ω : C(X,ℂ)) {r : ℝ}
    (kp : ∀ x y, 0 < K x y) (op : ∀ x, 0 < Ω x) (rp : 0 < r)
    (eig : ∀ x, (∫ y, (K x y).re*(Ω y).re ∂ν) = r*(Ω x).re)
local notation "J" => ContinuousMap.toLp 2 ν ℂ
local notation "T" => kernelOperator ν K

def swing (φ : X → ℝ) (h : X) (f : X → ℝ) :=
  ∫ x, weight Ω x * φ x * (f x - f (h*x)) ∂ν
def signal (φ : X → ℝ) (h : X) (F : X → ℂ) :=
  swing ν Ω φ h (fun x => (F x).re)^2 + swing ν Ω φ h (fun x => (F x).im)^2

def move (h : X) : trip X := (h,1,1)

omit [ν.IsMulLeftInvariant] in
include rp eig in
theorem reduced (h : X) {f g φ : X → ℝ} (cf : Continuous f) (cφ : Continuous φ) :
    readout (triple ν) (density K Ω r) (fun w => φ w.1) (move h)
      (fun w => f w.1 - g w.2.1) = swing ν Ω φ h f := by
  have cg : Continuous (fun x => φ x*(f x - f (h*x))) := by fun_prop
  have m := center_average ν K Ω rp eig _ cg
  unfold readout swing
  simp only [move,Prod.fst_mul,Prod.snd_mul,one_mul,sub_sub_sub_cancel_right,mul_assoc]
  exact m

variable {I : Type*} [Fintype I] (h : I → X) (φ : I → X → ℝ)
    (locality : Separate (fun i => move (h i)) (fun i w => φ i w.1) (density K Ω r))
    (regular : ∀ i, Continuous (φ i)) (bd : ∀ i x, |φ i x| ≤ 1)
    (unit : ‖ContinuousMap.toLp 2 ν ℂ Ω‖=1) {C : ℝ} (pc : 0 < C)
    (bal : ∀ i w, density K Ω r w ^2 ≤ C^2 * density K Ω r (move (h i)*w) *
      density K Ω r ((move (h i))⁻¹*w))

include kp op rp eig locality regular bd unit pc bal in
theorem bank (F G : C(X,ℂ)) :
    (∑ i, signal ν Ω (φ i) (h i) F) ≤
    (1+C)^2 * ∫ w : trip X, density K Ω r w * ‖F w.1-G w.2.1‖^2 ∂triple ν := by
  have normed := probability ν K Ω op rp eig unit
  have u := complex_bound (X:=trip X) (I:=I) (p:=density K Ω r) (triple ν) (continuous_density K Ω)
    (positive_density K Ω kp op rp) (fun i => move (h i)) (fun i w => φ i w.1) normed
    locality (fun i => (regular i).comp continuous_fst) (fun i w => bd i w.1)
    pc bal (G:=fun w => F w.1-G w.2.1) (by fun_prop)
  apply le_trans _ u
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [signal,Complex.sub_re,Complex.sub_im]
  rw [reduced ν K Ω rp eig (h i) (f:=fun x => (F x).re) (g:=fun x => (G x).re) (by fun_prop) (regular i),
      reduced ν K Ω rp eig (h i) (f:=fun x => (F x).im) (g:=fun x => (G x).im) (by fun_prop) (regular i)]

#print axioms reduced
#print axioms bank
end AllAtOnce
