import FiniteClock
import TorusGridTest
/-!
Finite measurements at integer physical times. At zero the measured norm
provides the convergence needed to pay for all later sampling errors.
-/
open Filter Set Real YM.Blocking YM.Wilson YM.Transfer YM.OperatorForm YM.PhysicalTime
open scoped Topology InnerProductSpace
noncomputable section
namespace ProbeClock

section Single
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
def Projects (L : Submodule ℂ V) (P : V →L[ℂ] V) : Prop :=
  ∀ v, P v ∈ L ∧ v - P v ∈ Lᗮ

def OneRate (S : V →L[ℂ] V) (Ω : V) (L : Submodule ℂ V) (a m : ℝ) : Prop :=
  ∀ x ∈ L, inner ℂ Ω x = 0 → m * ‖x‖^2 ≤ transferForm a S x

def output (S P : V →L[ℂ] V) (v : V) : ℕ → V
  | 0 => v
  | k+1 => run S P v (k+1)

theorem one_slot (S P : V →L[ℂ] V) (L : Submodule ℂ V)
    (hp : Projects L P) (v : V) (n : ℕ) :
    (inner ℂ v (output S P v n)).re =
      (inner ℂ (P v) (run S P v n)).re + if n=0 then ‖v-P v‖^2 else 0 := by
  cases n with
  | zero =>
    have orth := Submodule.inner_right_of_mem_orthogonal (hp v).1 (hp v).2
    have eq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
    rw [add_sub_cancel] at eq
    have self (x : V) : (inner ℂ x x).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [output,run,self,self,ite_eq_left rfl]
    simpa only [pow_two] using eq
  | succ n =>
    rw [output,run,ite_eq_right (Nat.succ_ne_zero n),add_zero]
    have ort := Submodule.inner_left_of_mem_orthogonal (hp (S (run S P v n))).1 (hp v).2
    rw [inner_sub_left,sub_eq_zero] at ort
    rw [ort]

def Agreement (S P : V →L[ℂ] V) (a m : ℝ) : Prop :=
  ∀ v, ∀ k : ℕ,
    |(inner ℂ v ((S ^ gridIndex a k) v)).re -
      (inner ℂ v (output S P v (gridIndex a k))).re| ≤
      a * (m + k*m^2/4) * ‖v‖^2

theorem projector_eq (L : Submodule ℂ V) [FiniteDimensional ℂ L] (P : V →L[ℂ] V)
    (hp : Projects L P) : P = L.starProjection := by
  ext v
  exact (Submodule.eq_starProjection_of_mem_orthogonal (hp v).1 (hp v).2).symm

variable [CompleteSpace V]
theorem samples (S P : V →L[ℂ] V) (L : Submodule ℂ V) [FiniteDimensional ℂ L]
    (D : V →ₗ.[ℂ] V) (Ω : V) {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (phys : VacuumHamiltonian S a Ω D)
    (tail : ∀ y ∈ Lᗮ, ‖S y‖ ≤ a*m/2 * ‖y‖)
    (hp : Projects L P) : Agreement S P a m := by
  rw [projector_eq L P hp]
  intro v k
  cases h : gridIndex a k with
  | zero =>
    rw [output,pow_zero]
    simp only [one_apply_eq_self,sub_self,abs_zero]
    positivity
  | succ n =>
    have c : (n+1:ℝ)*a ≤ k := by
      have t := (le_div_iff₀ ha).mp (Nat.floor_le (show 0 ≤ (k:ℝ)/a by positivity))
      change (gridIndex a k:ℝ) * a ≤ (k:ℝ) at t
      simpa only [h,Nat.cast_succ] using t
    have t := (on_rows S D Ω L ha hm phys tail v n).trans
      (mul_le_mul_of_nonneg_right (finite_horizon ha c) (norm_nonneg _))
    rw [output,← Complex.sub_re,← inner_sub_right]
    apply le_trans (Complex.abs_re_le_norm _)
    apply le_trans (norm_inner_le_norm _ _)
    exact (mul_le_mul_of_nonneg_left t (norm_nonneg _)).trans (by right; ring)

def Valid (S : V →L[ℂ] V) (Ω : V) (L : Submodule ℂ V) (a m : ℝ) : Prop :=
  FiniteDimensional ℂ L ∧ (∃ P, Projects L P) ∧
  (∀ P, Projects L P → Agreement S P a m) ∧
  (OneRate S Ω L a m → ∀ v, inner ℂ Ω v = 0 → ∀ n : ℕ,
    (inner ℂ v ((S^n) v)).re ≤ ‖v‖^2 * exp (-m * (n*a)))

theorem valid (S : V →L[ℂ] V) (Ω : V) (L : Submodule ℂ V) (D : V →ₗ.[ℂ] V)
    {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (phys : VacuumHamiltonian S a Ω D) (read : ProbeBridge.ReadsBand S D Ω L a m) :
    Valid S Ω L a m := by
  obtain ⟨_,fd,tail,_,_,rate,_⟩ := read
  refine ⟨fd,⟨L.starProjection,fun v => ⟨L.starProjection_apply_mem v,
    Submodule.sub_starProjection_mem_orthogonal v⟩⟩,?_,?_⟩
  · exact fun P => samples S P L D Ω ha hm phys tail
  · exact fun low => physical_power_estimate S Ω D ha phys (rate low).2
end Single

section Sequence
variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] (S P : ∀ i, V i →L[ℂ] V i)
    (a : ℕ → ℝ) (v : ∀ i, V i)

def reading (k i : ℕ) : ℝ :=
  (inner ℂ (v i) (output (S i) (P i) (v i) (gridIndex (a i) k))).re

theorem comparison (az : Tendsto a atTop (𝓝 0)) (m : ℝ)
    (ok : ∀ᶠ i in atTop, Agreement (S i) (P i) (a i) m)
    (w : ℕ → ℝ) :
    (∀ k, Tendsto (reading S P a v k) atTop (𝓝 (w k))) ↔
    (∀ k, Tendsto (gridPair S a v k) atTop (𝓝 (w k))) := by
  have err (zero : Tendsto (fun i => ‖v i‖^2) atTop (𝓝 (w 0))) (k : ℕ) :
      Tendsto (fun i => gridPair S a v k i - reading S P a v k i) atTop (𝓝 0) := by
    have limit : Tendsto (fun i => a i * (m+k*m^2/4) * ‖v i‖^2) atTop (𝓝 0) := by
      simpa only [zero_mul] using (az.mul_const (m+k*m^2/4)).mul zero
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ok,limit.eventually (gt_mem_nhds hε)] with i agree small
    rw [Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt (agree (v i) k) small
  constructor
  · intro data k
    have zero : Tendsto (fun i => ‖v i‖^2) atTop (𝓝 (w 0)) := by
      apply (data 0).congr'
      apply Eventually.of_forall
      intro i
      simp only [reading,gridIndex,Nat.cast_zero,zero_div,Nat.floor_zero,output]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (v i)).symm
    simpa only [sub_add_cancel,zero_add] using (err zero k).add (data k)
  · intro data k
    have zero : Tendsto (fun i => ‖v i‖^2) atTop (𝓝 (w 0)) := by
      apply (data 0).congr'
      apply Eventually.of_forall
      intro i
      simp only [gridPair,gridIndex,Nat.cast_zero,zero_div,Nat.floor_zero,pow_zero,one_apply_eq_self]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (v i)).symm
    simpa only [sub_sub_cancel,sub_zero] using (data k).sub (err zero k)
end Sequence
#print axioms one_slot
#print axioms projector_eq
#print axioms samples
#print axioms valid
#print axioms comparison
end ProbeClock
