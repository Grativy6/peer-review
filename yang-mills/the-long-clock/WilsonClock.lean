import Anchor

/-!
The spatial side, running coupling, and physical scale belong to
ONE family. A bound on the physical coefficient is not an input to
the obstruction. Both limits and the dyadic conversion are explicit.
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
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
    (v : ∀ q, series q)

theorem dial (hu : ∀ n, 0 < u n) (q : ℕ × ℕ) (s : ℝ) :
    budget (mesh A q) (beta u q) s = 2*A*s/((2:ℝ)^q.1*u q.1) := by
  change A/(2:ℝ)^q.1 * √(4/(u q.1)^2) * s = _
  rw [sqrt_div (by norm_num),sqrt_sq (hu _).le,show √(4:ℝ) = 2 by
    rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  ring

theorem physical_length (A : ℝ) (hA : 0 < A) (n : ℕ) :
    Tendsto (fun j : ℕ => mesh A (n,j) * YM.Variational135.side (cell (n,j))) atTop atTop := by
  have h : Tendsto (fun j : ℕ => (j:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num : (0:ℝ)≤2))
      tendsto_natCast_atTop_atTop
  exact (h.const_mul_atTop hA).congr (fun j => (length A (n,j)).symm)

theorem pinned_cost (q : ℕ × ℕ)
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (x y : Lp ℂ 2 (pathLaw (B.d (cell q))) →ₗᵢ[ℂ] Z)
    (pin : ∀ g, x (atSite (B.d (cell q)) 0 g) = y (atSite (B.d (cell q)) 0 g))
    (n : ℕ) :
    let z := hot (trans B q) (mesh A q) (v q)
    let e := atSite (B.d (cell q)) n z
    ‖x e-y e‖^2 ≤ 8*((n:ℝ)*mesh A q)*see B v 1 q := by
  intro z e
  have t := pinned_wilson (B.d (cell q)) (B.step (cell q)) x y pin z n
  have s := small_window (B.d (cell q)) (B.spacing_pos (cell q)) (B.step (cell q))
    (B.law (cell q)) (v q) n
  apply t.trans
  apply (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ)≤2)).trans_eq
  unfold see sample
  rw [Nat.cast_one]
  change 2*(4*((n:ℝ)*mesh A q)*returnAt (trans B q) (v q) (k (mesh A q))) =
    8*((n:ℝ)*mesh A q)*returnAt (trans B q) (v q) (k (mesh A q))
  ring

universe a₁ a₂ a₃

theorem speed_limit (hu : ∀ n, 0 < u n)
    {x y δ R : ℝ} (hy : 0 < y)
    (one : Tendsto (see B v 1) resolution (𝓝 x))
    (two : Tendsto (see B v 2) resolution (𝓝 y))
    (gap : 16*R*x < δ*y) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
    ∀ {J : Type a₁} {K : Type a₂} {L : Type a₃} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
      [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
      [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] (s D : ℝ),
      Slab (trans B (n,j)) (v (n,j)) J K L (mesh A (n,j)) (beta u (n,j)) s D →
      δ*norm2 B v (n,j) ≤ D → R*((2:ℝ)^n*u n) < 2*A*s := by
  apply (nested (fun q => ∀ {J : Type a₁} {K : Type a₂} {L : Type a₃} [NormedAddCommGroup J]
    [InnerProductSpace ℝ J] [CompleteSpace J]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] (s D : ℝ),
      Slab (trans B q) (v q) J K L (mesh A q) (beta u q) s D →
      δ*norm2 B v q ≤ D → R*((2:ℝ)^q.1*u q.1) < 2*A*s)).mp
  have h := necessary.{0,0,a₁,a₂,a₃} (trans B) (mesh A) (beta u) v (fun q => B.spacing_pos (cell q))
    (mesh_zero A) (fun q => B.law (cell q)) hy one two gap
  filter_upwards [h] with q w
  intro J K L _ _ _ _ _ _ _ _ _ s D test high
  have e := w s D test high
  rw [dial hu q] at e
  exact (lt_div_iff₀ (mul_pos (by positivity) (hu _))).mp e

#print axioms dial
#print axioms physical_length
#print axioms pinned_cost
#print axioms speed_limit
end LongClock

