import BandLimit
import Mathlib.Tactic.Abel

/-!
Approximate many full steps by powers of a single compressed matrix.
The return to the measured space costs two factors of the tail error.
-/
open Filter YM.Wilson
open scoped InnerProductSpace Topology
noncomputable section
namespace ProbeClock
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def run (S P : V →L[ℂ] V) (v : V) : ℕ → V
  | 0 => P v
  | n+1 => P (S (run S P v n))

theorem misfit (S P : V →L[ℂ] V)
    (cp : ∀ x, ‖P x‖ ≤ ‖x‖)
    (cs : ∀ x, ‖S x‖ ≤ ‖x‖)
    {ε : ℝ} (tail : ∀ x, ‖S (x-P x)‖ ≤ ε*‖x-P x‖) (x y : V) :
    ‖P (S x)-P (S y)‖ ≤ ε*‖x-P x‖+‖P x-y‖ := by
  rw [← map_sub,← map_sub]
  refine (cp _).trans ?_
  rw [show x-y=(x-P x)+(P x-y) by abel, map_add]
  exact (norm_add_le _ _).trans (add_le_add (tail x) (cs _))

theorem iterate (S P : V →L[ℂ] V)
    (cp : ∀ x, ‖P x‖ ≤ ‖x‖)
    (cq : ∀ x, ‖x-P x‖ ≤ ‖x‖)
    (cs : ∀ x, ‖S x‖ ≤ ‖x‖)
    {ε : ℝ} (he : 0 ≤ ε)
    (tail : ∀ x, ‖S (x-P x)‖ ≤ ε*‖x-P x‖)
    (image : ∀ x, ‖S x-P (S x)‖ ≤ ε*‖x‖) (v : V) (n : ℕ) :
    ‖P ((S^(n+1)) v)-run S P v (n+1)‖ ≤ (ε+n*ε^2)*‖v‖ ∧
    ‖(S^(n+1)) v-run S P v (n+1)‖ ≤ (2*ε+n*ε^2)*‖v‖ := by
  have con (k : ℕ) : ‖(S^k) v‖ ≤ ‖v‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (cs _).trans ih
  have residual (k : ℕ) : ‖(S^(k+1)) v-P ((S^(k+1)) v)‖ ≤ ε*‖v‖ := by
    rw [pow_succ',mul_apply_eq_comp]
    exact (image _).trans (mul_le_mul_of_nonneg_left (con k) he)
  have p : ‖P ((S^(n+1)) v)-run S P v (n+1)‖ ≤ (ε+n*ε^2)*‖v‖ := by
    induction n with
    | zero =>
      simpa [run] using (misfit S P cp cs tail v (P v)).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left (cq v) he) ‖P v - P v‖)
    | succ k ih =>
      rw [pow_succ' S (k+1),mul_apply_eq_comp,run]
      apply le_trans (misfit S P cp cs tail _ _)
      rw [Nat.cast_succ]
      linarith only [ih,mul_le_mul_of_nonneg_left (residual k) he]
  refine ⟨p,?_⟩
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (P ((S^(n+1)) v)) _)
  linarith only [p,residual n]

variable [CompleteSpace V]

theorem on_rows (S : V →L[ℂ] V) (D : V →ₗ.[ℂ] V) (Ω : V)
    (L : Submodule ℂ V) [FiniteDimensional ℂ L] {a m : ℝ}
    (ha : 0 < a) (hm : 0 < m) (phys : VacuumHamiltonian S a Ω D)
    (tail : ∀ y ∈ Lᗮ, ‖S y‖ ≤ a*m/2*‖y‖) (v : V) (n : ℕ) :
    ‖(S^(n+1)) v-run S L.starProjection v (n+1)‖ ≤
      (2*(a*m/2)+n*(a*m/2)^2)*‖v‖ := by
  have norm (x : V) : ‖L.starProjection x‖^2 + ‖x-L.starProjection x‖^2 = ‖x‖^2 := by
    have o := Submodule.inner_right_of_mem_orthogonal (L.starProjection_apply_mem x)
      (Submodule.sub_starProjection_mem_orthogonal x)
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o
    rw [add_sub_cancel] at h
    simpa only [pow_two] using h.symm
  have cp (x : V) : ‖L.starProjection x‖ ≤ ‖x‖ := by
    nlinarith [norm x,norm_nonneg x,sq_nonneg ‖x-L.starProjection x‖]
  have cq (x : V) : ‖x-L.starProjection x‖ ≤ ‖x‖ := by
    nlinarith [norm x,norm_nonneg x,sq_nonneg ‖L.starProjection x‖]
  obtain ⟨sym,con⟩ := ProbeBridge.symm_norm S D Ω ha phys
  have he : 0 ≤ a*m/2 := by positivity
  exact (iterate S L.starProjection cp cq con he
    (fun x => tail _ (Submodule.sub_starProjection_mem_orthogonal x))
    (ProbeBridge.capture_image S L sym he tail) v n).2

theorem finite_horizon {n : ℕ} {a m T : ℝ} (ha : 0 < a)
    (clock : (n+1:ℝ)*a ≤ T) :
    2*(a*m/2)+n*(a*m/2)^2 ≤ a*(m+T*m^2/4) := by
  have k : n*a ≤ T := by linarith
  linarith only [mul_le_mul_of_nonneg_right k (mul_nonneg ha.le (sq_nonneg m))]

#print axioms misfit
#print axioms iterate
#print axioms on_rows
#print axioms finite_horizon
end ProbeClock

