import Budget
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A scalar version of the last energy comparison. The existence of
the diagram, the clipped estimates and the transport derivative estimate
are inputs. The cost, integrals and absorption below are actual bounds. -/
open Set Filter
noncomputable section
namespace TraceWindow

/-- Integrate the threshold formula after substituting Z(t)=h-t-C(t),
for a domain of length one and first moment μ. -/
def energy (h μ : ℝ) (C : ℝ → ℝ) :=
  3*h^2 - 2*h*μ - 2 * ∫ t in (-h)..h, C t

structure Bridge (h gap scale S : ℝ) where
  left : ℝ → ℝ
  right : ℝ → ℝ
  path : ℝ → ℝ → ℝ
  μ₀ : ℝ
  μ₁ : ℝ
  err : ℝ
  c₀ : Continuous left
  c₁ : Continuous right
  pos : 0 < h
  budget : 0 < gap
  separation : gap ≤ energy h μ₀ left - energy h μ₁ right
  swallow : 2*h*|μ₁-μ₀| + 8*h*err ≤ gap/2
  start : ∀ t ∈ Icc (-h) h, |left t - path t 0| ≤ err
  finish : ∀ t ∈ Icc (-h) h, |right t - path t 1| ≤ err
  smooth : ∀ t ∈ Icc (-h) h, Differentiable ℝ (path t)
  transport : ∀ t ∈ Icc (-h) h, ∀ x ∈ Ioo (0:ℝ) 1, |deriv (path t) x| ≤ scale/S

variable {h gap scale S : ℝ}

theorem pointwise (b : Bridge h gap scale S) (t : ℝ) (ht : t ∈ Icc (-h) h) :
    |b.right t - b.left t| ≤ 2*b.err + scale/S := by
  have c := b.smooth t ht
  obtain ⟨x,hx,e⟩ := exists_deriv_eq_slope (b.path t) (by norm_num : (0:ℝ)<1)
    c.continuous.continuousOn c.differentiableOn
  have tr := b.transport t ht x hx
  rw [e,sub_zero,div_one] at tr
  rw [abs_le]
  constructor <;> linarith [abs_le.mp tr, abs_le.mp (b.start t ht), abs_le.mp (b.finish t ht)]

theorem energy_transfer (b : Bridge h gap scale S) (pos : 0 < S) :
    S ≤ 8*h*scale/gap := by
  have hp := b.pos
  have lo : -h ≤ h := by linarith
  have int := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=-h) (b:=h) (C:=2*b.err+scale/S) (f:=fun t => b.right t - b.left t)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le lo] at ht
      exact pointwise b t ⟨ht.1.le,ht.2⟩)
  rw [intervalIntegral.integral_sub (b.c₁.intervalIntegrable _ _) (b.c₀.intervalIntegrable _ _),
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr lo)] at int
  have diff := b.separation
  unfold energy at diff
  have mu := mul_le_mul_of_nonneg_left (le_abs_self (b.μ₁-b.μ₀)) hp.le
  have key : gap ≤ 8*h*(scale/S) := by
    linarith [b.swallow,(abs_le.mp int).2]
  rw [← mul_div_assoc,le_div_iff₀ pos] at key
  rw [le_div_iff₀ b.budget]
  rwa [mul_comm S gap]

/-- The near/far input to the fixed-interval proof, prior to integration.
K absorbs the constants in the transport estimate. -/
def GraphInput (f : ℝ → ℝ) (J : ℕ) (X η σ h gap K : ℝ) : Prop :=
  ∀ j ≤ J, ∀ a ∈ Window (2*X^(-η)) j, 1 ≤ |iteratedDeriv j f a| →
    Fits (iteratedDeriv j f) X η σ a →
    Nonempty (Bridge h gap (K * (Real.log X)^4 * X^(η/2+σ)) |iteratedDeriv j f a|)

theorem graph_to_bound {f : ℝ → ℝ} {J : ℕ} {X η σ K : ℝ}
    (w : GraphInput f J X η σ h gap K) : GraphBound f J X η σ (8*h*K/gap) := by
  intro j hj a ha s fits
  obtain ⟨b⟩ := w j hj a ha s fits
  exact (energy_transfer b (lt_of_lt_of_le zero_lt_one s)).trans (le_of_eq (by ring))

#print axioms pointwise
#print axioms energy_transfer
#print axioms graph_to_bound
end TraceWindow
