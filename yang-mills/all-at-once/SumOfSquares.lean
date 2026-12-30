import SpatialReply
/-! Bessel's inequality in the unnormalized weighted integral.
There is no factor for the number of active tests. -/
open MeasureTheory BothTurns
noncomputable section
namespace AllAtOnce
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {p : X → ℝ} (cp : Continuous p)
    (pos : ∀ x, 0 < p x)

def dot (p f g : X → ℝ) := ∫ x, p x * f x * g x ∂μ

variable {I : Type*} [Fintype I] {s : I → X → ℝ} (cs : ∀ i, Continuous (s i))

include cp cs in
theorem row (a : I → ℝ) {g : X → ℝ} (cg : Continuous g) :
    dot μ p (fun x => ∑ i, a i * s i x) g = ∑ i, a i * dot μ p (s i) g := by
  unfold dot
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [integral_finsetSum (f:=fun i x => p x * (a i*s i x) * g x) _ (fun i _ =>
    int μ (f:=fun x => p x * (a i*s i x) * g x) ((cp.mul (continuous_const.mul (cs i))).mul cg))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)

include cp cs in
theorem diagonalize (a : I → ℝ)
    (off : ∀ i j, i ≠ j → dot μ p (s i) (s j) = 0) :
    let g := fun x => ∑ i, a i * s i x
    dot μ p g g = ∑ i, a i ^2 * dot μ p (s i) (s i) := by
  classical
  intro g
  have cg : Continuous g := continuous_finsetSum _ fun i _ => continuous_const.mul (cs i)
  rw [row μ cp cs a cg]
  apply Finset.sum_congr rfl
  intro i _
  have rev : dot μ p (s i) g = dot μ p g (s i) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  rw [rev,row μ cp cs a (cs i),Finset.sum_eq_single i, sq,mul_assoc]
  · intro j _ ne
    rw [off _ _ ne,mul_zero]
  · simp

include cp pos in
theorem energy (C : ℝ) {u f : X → ℝ} (cu : Continuous u) (cf : Continuous f) :
    2*C*dot μ p u f ≤ dot μ p u u + C^2*dot μ p f f := by
  unfold dot
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (int μ (f:=fun x => p x *u x*u x) (by fun_prop)) (int μ (f:=fun x => C^2*(p x*f x*f x)) (by fun_prop))]
  refine integral_mono (int μ (by fun_prop)) (int μ (by fun_prop)) fun x => ?_
  linarith only [mul_nonneg (pos x).le (sq_nonneg (u x-C*f x))]

include cp pos cs in
theorem simultaneous {C : ℝ} (hC : 0 < C)
    (off : ∀ i j, i ≠ j → dot μ p (s i) (s j) = 0)
    (bd : ∀ i, dot μ p (s i) (s i) ≤ C)
    {f : X → ℝ} (cf : Continuous f) :
    (∑ i, dot μ p (s i) f ^2) ≤ C * dot μ p f f := by
  let a := fun i => dot μ p (s i) f
  let g := fun x => ∑ i, a i * s i x
  have cg : Continuous g := continuous_finsetSum _ fun i _ => continuous_const.mul (cs i)
  have eq : dot μ p g f = ∑ i, a i ^ 2 := by
    rw [row μ cp cs a cf]
    simp only [a,sq]
  have b : dot μ p g g ≤ C * ∑ i, a i ^ 2 := by
    rw [diagonalize μ cp cs a off,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (bd i) (sq_nonneg _)).trans_eq (mul_comm _ _)
  have e := energy μ cp pos C cg cf
  rw [eq] at e
  change (∑ i, a i ^ 2) ≤ C * dot μ p f f
  apply le_of_mul_le_mul_left _ hC
  linarith only [e,b]

#print axioms row
#print axioms diagonalize
#print axioms energy
#print axioms simultaneous
end AllAtOnce
