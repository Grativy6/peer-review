import Variance
import OneDirection
/-! Quadratic test cost via Room B's orthogonality and the All at Once square identity. -/
open MeasureTheory BothTurns AllAtOnce OrchardDirection
open scoped ComplexOrder
noncomputable section
namespace RareResponse
set_option maxHeartbeats 1300000
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {p : X → ℝ} (cp : Continuous p) (pos : ∀ x, 0 < p x)
    {I : Type*} [Fintype I] (h : I → X) (f : I → X → ℝ)
    (geo : Separate h (fun _ _ => 0) p) (arr : Directed h f) (cf : ∀ i, Continuous (f i))
    {C : ℝ} (pc : 0 < C)
    (bal : ∀ i x, p x ^ 2 ≤ C^2*p (h i*x)*p ((h i)⁻¹*x))

def bill (p : X → ℝ) (C : ℝ) (g : X) (l : X → ℝ) :=
  (1+C)*((∫ x, p x*(l x)^2 ∂μ) + C*(∫ x, p x*(l (g*x))^2 ∂μ))

include cp pos geo arr cf pc bal in
theorem pay {g : X → ℝ} (cg : Continuous g) :
    (∑ i, (2 * readout μ p (f i) (h i) g - bill μ p C (h i) (f i))) ≤
      ∫ x, p x * g x ^ 2 ∂μ := by
  let s := fun i => score p (f i) (h i)
  have cs (i) : Continuous (s i) := smooth_score cp pos (cf i) (h i)
  have off (i j) (ne : i ≠ j) : dot μ p (s i) (s j) = 0 :=
    off_diagonal h f μ cp pos geo.commute geo.mixed arr cf ne
  let a := fun _ : I => (1:ℝ)
  let t := fun x => ∑ i, a i * s i x
  have ct : Continuous t := continuous_finsetSum _ (fun i _ => continuous_const.mul (cs i))
  have e := AllAtOnce.energy μ cp pos 1 ct cg
  have tt : dot μ p t t = ∑ i, dot μ p (s i) (s i) := by
    simpa only [t,a,one_pow,one_mul] using diagonalize μ cp cs a off
  have b : dot μ p t t ≤ ∑ i, bill μ p C (h i) (f i) := by
    rw [tt]
    exact Finset.sum_le_sum fun i _ => score_cost μ cp pos (h i) pc (bal i) (cf i)
  have tg : dot μ p t g = ∑ i, readout μ p (f i) (h i) g := by
    rw [row μ cp cs a cg]
    apply Finset.sum_congr rfl
    intro i _
    rw [show a i = 1 from rfl,one_mul]
    exact integrate μ cp pos (cf i) cg (h i)
  have gg : dot μ p g g = ∫ x, p x*g x^2 ∂μ := by simp only [dot,sq,mul_assoc]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← tg,← gg]
  linarith only [b,e]

def costWeight (p : X → ℝ) (g : X) (C : ℝ) (x : X) :=
  (1+C) * (p x + C * p (g⁻¹*x))

include cp in
theorem cost_identity (g : X) (C : ℝ) {l : X → ℝ} (cl : Continuous l) :
    bill μ p C g l = ∫ x, costWeight p g C x * (l x)^2 ∂μ := by
  have ci := integral_mul_left_eq_self (μ:=μ) (fun x => p x * l (g*x)^2) g⁻¹
  simp only [mul_inv_cancel_left] at ci
  have c : Continuous (fun x => C * (p (g⁻¹*x) * l x ^ 2)) := by fun_prop
  unfold bill costWeight
  rw [← ci,← integral_const_mul,← integral_add (int μ (f:=fun x => p x * l x^2) (by fun_prop)) (int μ c),
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

variable [SecondCountableTopology X] (K : C(X,C(X,ℂ))) (Ω : C(X,ℂ)) {r : ℝ}
    (rp : 0 < r) (eig : ∀ x, (∫ y, (K x y).re*(Ω y).re ∂μ) = r*(Ω x).re)

omit [μ.IsMulLeftInvariant] in
include rp eig in
theorem bill_center (g : X) (C : ℝ) {l : X → ℝ} (cl : Continuous l) :
    bill (triple μ) (density K Ω r) C (move g) (fun y => l y.1) =
      bill μ (weight Ω) C g l := by
  unfold bill
  rw [center_average μ K Ω rp eig (fun x => l x^2) (cl.pow 2)]
  change (1+C)*(_+C*(∫ y : trip X, density K Ω r y * (l (g*y.1))^2 ∂triple μ)) = _
  rw [center_average μ K Ω rp eig (fun x => l (g*x)^2) (by fun_prop)]
#print axioms pay
#print axioms cost_identity
#print axioms bill_center
end RareResponse
