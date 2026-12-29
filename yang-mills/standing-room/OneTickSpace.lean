import OneVoice
/-! The scale here is one real lattice tick divided by the mesh.
Loss of the entire span is bounded directly at this scale. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace StandingRoom
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open BothTurns LongClock LastSignal YM.Mosco
open Real (exp exp_pos)
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable (z : ℕ → ∀ i, series i)

section Transfer
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {I : Type*} [Fintype I]

theorem small_image (v : I → H) {c : ℝ} (hc : 0 < c)
    (size : Fintype.card I * c ≤ (1:ℝ)/2) (live : ∀ i, 0 < ‖v i‖)
    (sep : ∀ i j, i ≠ j → ‖inner ℂ (v i) (v j)‖ ≤ c*‖v i‖*‖v j‖)
    (A : H →ₗ[ℂ] G) {d : ℝ} (hd : 0 < d)
    (small : ∀ i, ‖A (v i)‖^2 ≤ c^2*d*‖v i‖^2) :
    ∀ x ∈ Submodule.span ℂ (Set.range v), ‖A x‖^2 ≤ d*‖x‖^2 := by
  intro x hx
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  let V := ∑ i, a i • v i
  have p := Real.sqrt_pos.mpr hd
  have l (i : I) : ‖A (v i)‖ ≤ c*Real.sqrt d*‖v i‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hd.le]
    exact small i
  have k : ‖A V‖ ≤ Real.sqrt d*‖V‖ := by
    unfold V
    rw [map_sum]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : I, c*Real.sqrt d*(2*‖V‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul,norm_smul]
        apply (mul_le_mul_of_nonneg_left (l i) (norm_nonneg _)).trans
        have h := mul_le_mul_of_nonneg_left (coefficient v hc size live sep a i) (mul_pos hc p).le
        unfold V
        linarith only [h]
      _ ≤ Real.sqrt d*‖V‖ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_right size (mul_nonneg p.le (norm_nonneg V))]
  have h := pow_le_pow_left₀ (norm_nonneg _) k 2
  rw [mul_pow,Real.sq_sqrt hd.le] at h
  exact h
end Transfer

def step (i : ℕ × ℕ) : series i →ₗ[ℂ] Lp ℂ 2 (pathLaw (B.d (cell i))) :=
  (atSite (B.d (cell i)) 0).toLinearMap - (atSite (B.d (cell i)) 1).toLinearMap
def cost (i : ℕ × ℕ) (v : series i) := ‖step B i v‖^2

theorem cost_eq (i : ℕ × ℕ) (v : series i) :
    cost B i v = 2*(‖v‖^2 - (inner ℂ v (LongClock.trans B i v)).re) := by
  have e : inner ℂ (atSite (B.d (cell i)) 0 v) (atSite (B.d (cell i)) 1 v) =
      inner ℂ v (((LongClock.trans B i)^1) v) :=
    LongClock.reading (B.d (cell i)) (B.step (cell i)) v 1
  rw [pow_one] at e
  change ‖atSite (B.d (cell i)) 0 v-atSite (B.d (cell i)) 1 v‖^2 = _
  rw [norm_sub_sq (𝕜:=ℂ),LinearIsometry.norm_map,LinearIsometry.norm_map]
  change ‖v‖^2-2*(inner ℂ (atSite (B.d (cell i)) 0 v) (atSite (B.d (cell i)) 1 v)).re
    +‖v‖^2 = _
  rw [e];ring

theorem combine_tick {i : ℕ × ℕ} {b : ℕ} {s : Finset ℕ} {c e t : ℝ}
    (hc : 0 < c) (ht : 0 < t) (size : s.card*c ≤ (1:ℝ)/2)
    (all : Crowd B z i b e c s) (bad : ∀ n ∈ s, ¬ Here B z i n (c^2*t/2)) :
    ∀ v ∈ combinations B z i s, cost B i v ≤ t*mesh A i*‖v‖^2 := by
  have dim : (Fintype.card s : ℝ)*c ≤ 1/2 := by rw [Fintype.card_coe];exact size
  have l (j : s) : 0 < ‖voices B z i s j‖ := (all.1 j.val j.property).1
  apply small_image _ hc dim l (pair_bound B z all) (step B i)
    (mul_pos ht (B.spacing_pos (cell i)))
  intro j
  have k := lt_of_not_ge (bad j.val j.property)
  change measured B z i j.val <
    2*(1-exp (-(c^2*t/2)*mesh A i))*‖chosen B z i j.val‖^2 at k
  exact k.le.trans (mul_le_mul_of_nonneg_right
    (by linarith only [Real.add_one_le_exp (-(c^2*t/2)*mesh A i)]) (sq_nonneg _))

#print axioms small_image
#print axioms cost_eq
#print axioms combine_tick
end StandingRoom
