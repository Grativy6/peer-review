import Bridge
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Applying the conditional theorem to actual finite translated sums.
The positions and real coefficients are free data. An application to
primes has to supply the mass estimate and the graph hypotheses. -/
noncomputable section
open Finset Filter
namespace TraceWindow

variable {ι : Type*}

def response (s : Finset ι) (c x : ι → ℝ) (ψ : ℝ → ℝ) : ℝ → ℝ :=
  fun t => ∑ i ∈ s, c i * ψ (x i+t)

theorem smooth_response (s : Finset ι) (c x : ι → ℝ) {ψ : ℝ → ℝ}
    (h : Smooth ψ) : Smooth (response s c x ψ) := by
  intro k
  unfold response
  refine ContDiff.sum fun i _ => ?_
  have a := h k
  fun_prop

theorem response_deriv (s : Finset ι) (c x : ι → ℝ) {ψ : ℝ → ℝ}
    (h : Smooth ψ) (n : ℕ) (a : ℝ) :
    iteratedDeriv n (response s c x ψ) a = response s c x (iteratedDeriv n ψ) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [response,sum_empty]
    exact iteratedDeriv_fun_const_zero
  | @insert i s hi ih =>
    have wrap (f : ℝ → ℝ) : response (insert i s) c x f =
        (fun t => c i * f (x i+t)) + response s c x f := by
      funext t; simp [response,sum_insert,hi]
    have hh : ContDiff ℝ n (fun t : ℝ => c i * ψ (x i+t)) := by
      have q := h n
      fun_prop
    rw [wrap,wrap,iteratedDeriv_add hh.contDiffAt (smooth_response s c x h n).contDiffAt,
      iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_add,ih]
    rfl

theorem response_cap (s : Finset ι) (c x : ι → ℝ) (ψ : ℝ → ℝ) {J : ℕ} {X η C : ℝ}
    (h : Smooth ψ)
    (unit : ∀ j : ℕ, j ≤ J+3 → ∀ z, |iteratedDeriv j ψ z| ≤ 1)
    (mass : ∑ i ∈ s, |c i| ≤ C*X^((1:ℝ)/2)) :
    Cap (response s c x ψ) J X η C := by
  intro j hj a _
  rw [response_deriv s c x h]
  unfold response
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) mass)
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (unit j hj _)

/-- Specialization to a 0.01 exponent allowance. The test and finite
data may be chosen after X. The graph hypothesis appears before the
conclusion, never as an axiom. -/
theorem finite_window :
    ∃ η σ θ : ℝ, 0 < η ∧ η < 1 ∧ 0 < σ ∧ σ < 1 ∧ 0 < θ ∧
      2*η+4*θ < σ ∧ η/2+σ < 1/100 ∧
      ∀ C h gap K : ℝ, 0 < h → 0 < gap → 0 < K →
        ∀ᶠ X : ℝ in atTop, ∀ (s : Finset ℕ) (c x : ℕ → ℝ) (ψ : ℝ → ℝ),
          Smooth ψ → (∀ j : ℕ, j ≤ 370 → ∀ z, |iteratedDeriv j ψ z| ≤ 1) →
          (∑ i ∈ s, |c i|) ≤ C*X^((1:ℝ)/2) →
          GraphInput (response s c x ψ) 367 X η σ h gap K →
          |∑ i ∈ s, c i * ψ (x i)| < X^((1:ℝ)/100) := by
  obtain ⟨η,σ,θ,a,b,c,d,e,f,g,applyBound⟩ := at_one_percent
  refine ⟨η,σ,θ,a,b,c,d,e,f,g,?_⟩
  intro C h gap K hp gp kp
  filter_upwards [applyBound C (8*h*K/gap) (by positivity)] with X bound
  intro s coeff x ψ sm unit mass graph
  have conclusion := bound (response s coeff x ψ) (smooth_response s coeff x sm)
    (response_cap s coeff x ψ sm unit mass) (graph_to_bound graph)
  simpa [response] using conclusion

#print axioms smooth_response
#print axioms response_deriv
#print axioms response_cap
#print axioms finite_window
end TraceWindow
