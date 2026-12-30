import Reweight
/-! The noninterference condition is a zero mixed log difference, together
with invariance of each mask under every other active turn. -/
open MeasureTheory BothTurns
noncomputable section
namespace AllAtOnce
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {p : X → ℝ} (cp : Continuous p) (pos : ∀ x, 0 < p x)

variable {I : Type*} [Fintype I] (h : I → X) (f : I → X → ℝ)

structure Separate (p : X → ℝ) : Prop where
  commute : ∀ i j, i ≠ j → (h i)*(h j) = (h j)*(h i)
  localMask : ∀ i j, i ≠ j → ∀ x, f j (h i*x) = f j x
  mixed : ∀ i j, i ≠ j → ∀ x, p (h i*(h j*x))*p x = p (h i*x)*p (h j*x)

omit [MeasurableSpace X] [BorelSpace X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [Fintype I] in
include pos in
theorem unchanged (ok : Separate h f p) {i j : I} (ne : i ≠ j) (x : X) :
    score p (f j) (h j) (h i*x) = score p (f j) (h j) x := by
  have c : (h j)⁻¹ * h i = h i * (h j)⁻¹ :=
    (Commute.inv_left (show Commute (h j) (h i) from ok.commute _ _ ne.symm)).eq
  have e := ok.mixed _ _ ne ((h j)⁻¹*x)
  rw [mul_inv_cancel_left] at e
  have u : p (h i*((h j)⁻¹*x))/p (h i*x) = p ((h j)⁻¹*x)/p x := by
    rw [div_eq_div_iff (pos _).ne' (pos _).ne']
    linarith only [e]
  rw [score,score,← mul_assoc,c,mul_assoc,u,ok.localMask _ _ ne,ok.localMask _ _ ne]

def readout (μ : Measure X) (p f : X → ℝ) (h : X) (g : X → ℝ) :=
  ∫ x, p x * f x * (g x - g (h*x)) ∂μ

variable (unit : (∫ x, p x ∂μ) = 1)
    (ok : Separate h f p)
    (cf : ∀ j, Continuous (f j)) (bd : ∀ j x, |f j x| ≤ 1)
    {C : ℝ} (coef : 0 < C)
    (bal : ∀ j x, p x ^ 2 ≤ C^2*p (h j*x)*p ((h j)⁻¹*x))

include cp pos unit ok cf bd coef bal
theorem real_bound {g : X → ℝ} (cg : Continuous g) :
    (∑ j, readout μ p (f j) (h j) g ^ 2) ≤ (1+C)^2 * ∫ x, p x * g x ^ 2 ∂μ := by
  let R := fun j => score p (f j) (h j)
  have cs (j) : Continuous (R j) := smooth_score cp pos (cf j) (h j)
  have ortho (i j) (ne : i ≠ j) : dot μ p (R i) (R j) = 0 :=
    invisible μ cp pos (cf i) (cs j) (h i) (unchanged pos h f ok ne)
  have le (j) : dot μ p (R j) (R j) ≤ (1+C)^2 := by
    have u := score_price μ cp pos (h j) coef (bal j) (cf j) (bd j)
    rwa [unit,mul_one] at u
  have e (j) : readout μ p (f j) (h j) g = dot μ p (R j) g :=
    (integrate μ cp pos (cf j) cg (h j)).symm
  simp_rw [e]
  have sq : dot μ p g g = ∫ x, p x*g x^2 ∂μ := by simp only [dot,sq,mul_assoc]
  rw [← sq]
  exact simultaneous μ cp pos cs (by positivity) ortho le cg

theorem complex_bound {G : X → ℂ} (cg : Continuous G) :
    (∑ j, ((readout μ p (f j) (h j) (fun x => (G x).re))^2 +
      (readout μ p (f j) (h j) (fun x => (G x).im))^2)) ≤
      (1+C)^2 * ∫ x, p x * ‖G x‖^2 ∂μ := by
  have r := real_bound μ cp pos h f unit ok cf bd coef bal (Complex.continuous_re.comp cg)
  have i := real_bound μ cp pos h f unit ok cf bd coef bal (Complex.continuous_im.comp cg)
  have num (x) : p x*‖G x‖^2 = p x*(G x).re^2 + p x*(G x).im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
  simp_rw [num]
  rw [integral_add (int μ (f:=fun x => p x*(G x).re^2) (by fun_prop))
    (int μ (f:=fun x => p x*(G x).im^2) (by fun_prop)),mul_add,Finset.sum_add_distrib]
  exact add_le_add r i

#print axioms unchanged
#print axioms real_bound
#print axioms complex_bound
end AllAtOnce
