import WilsonClock
/-!
Volume-uniform statement using the physical running law itself.
All qualifying updates are tested on the stationary SU(2) family.
No hypothesis on an initial norm, matching or spectral gap.
-/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace LongClock
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open Real
attribute [local instance] full

variable {u : ℕ → ℝ} {A b₀ : ℝ}

theorem prefactor (hA : 0 < A) (running : PhysicalRunning 2 A b₀ u) :
    Tendsto (fun n : ℕ => A*√((4/(u n)^2)/(n:ℝ))) atTop
      (𝓝 (A*√(8*b₀*log 2))) :=
  (leading hA running).sqrt.const_mul A

theorem cost_identity (A : ℝ) (u : ℕ → ℝ) (n j : ℕ) (hn : 0 < n) (s : ℝ) :
    mesh A (n,j)*√(beta u (n,j))*s =
      A*√((4/(u n)^2)/(n:ℝ)) * (s*√(n:ℝ)/2^n) := by
  change A/(2:ℝ)^n * √(4/(u n)^2) * s = _
  rw [Real.sqrt_div (by positivity : 0 ≤ 4/(u n)^2)]
  have k : 0 < √(n:ℝ) := by positivity
  field_simp

universe a₁ a₂ a₃
theorem stalls (B : Family u A) (hA : 0 < A) (running : PhysicalRunning 2 A b₀ u)
    (sMax : ℕ → ℝ) (slow : Tendsto (fun n => sMax n * √(n:ℝ) / 2^n) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (j : ℕ) (z : series (n,j)),
      ∀ {J : Type a₁} {K : Type a₂} {L : Type a₃}
        [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
        [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
        [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] (s D : ℝ),
        Slab (trans B (n,j)) z J K L (mesh A (n,j)) (beta u (n,j)) s D →
        s ≤ sMax n → D ≤ ε * returnAt (trans B (n,j)) z (k (mesh A (n,j))) := by
  have a : Tendsto (fun n : ℕ => A/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have small := (a.const_mul 64).add (((prefactor hA running).mul slow).const_mul 16)
  rw [mul_zero,mul_zero,mul_zero,add_zero] at small
  filter_upwards [small.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with n h hn
  intro j z J K L _ _ _ _ _ _ _ _ _ s D data q
  have c := B.spacing_pos (cell (n,j))
  have e := (absolute _ _ c (B.law (cell (n,j))) data).2
  apply e.trans
  apply mul_le_mul_of_nonneg_right _ ((returns _ _ c (B.law (cell (n,j)))).pos _)
  have p := mul_le_mul_of_nonneg_left q
    (mul_nonneg c.le (Real.sqrt_nonneg (beta u (n,j))))
  change mesh A (n,j)*√(beta u (n,j))*s ≤ mesh A (n,j)*√(beta u (n,j))*sMax n at p
  rw [cost_identity A u n j hn (sMax n)] at p
  change 64*(A/(2:ℝ)^n)+16*(mesh A (n,j)*√(beta u (n,j))*s) ≤ ε
  linarith only [h,p]

theorem running_obstruction (hu : ∀ n, 0 < u n) (hA : 0 < A) (hb : 0 < b₀)
    (running : PhysicalRunning 2 A b₀ u) :
    ∃ B : Family u A, ∀ sMax : ℕ → ℝ,
      Tendsto (fun n => sMax n * √(n:ℝ) / 2^n) atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ (j : ℕ) (z : series (n,j)),
      ∀ {J : Type a₁} {K : Type a₂} {L : Type a₃}
        [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
        [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
        [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] (s D : ℝ),
        Slab (trans B (n,j)) z J K L (mesh A (n,j)) (beta u (n,j)) s D →
        s ≤ sMax n → D ≤ ε * returnAt (trans B (n,j)) z (k (mesh A (n,j))) := by
  obtain ⟨B⟩ := (running_family hu hA hb running).1
  exact ⟨B,fun _ slow _ he => stalls B hA running _ slow he⟩

#print axioms prefactor
#print axioms cost_identity
#print axioms stalls
#print axioms running_obstruction
end LongClock

