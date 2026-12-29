import SmallLink
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace BothTurns
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open LongClock LastSignal YM.Mosco
open Real (exp exp_pos)
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable (z : ℕ → ∀ i, series i)

theorem hot_live (i : ℕ × ℕ) (n : ℕ)
    (orth : champion B z i n i ∈ (ℂ ∙ (B.ω (cell i)))ᗮ)
    (nz : champion B z i n i ≠ 0) :
    chosen B z i n ∈ (ℂ ∙ B.ω (cell i))ᗮ ∧ chosen B z i n ≠ 0 := by
  obtain ⟨sa,nn,_,_,eq,ker,_⟩ := B.physical (cell i)
  obtain ⟨sg,gen⟩ := heat_laws _ sa nn
  have ha := B.spacing_pos (cell i)
  have t : 0 ≤ (((n+2)*k (mesh A i):ℕ):ℝ) * mesh A i :=
    mul_nonneg (Nat.cast_nonneg _) ha.le
  unfold chosen prepared LongClock.trans
  rw [← eq,semigroup_block_power sg ha.le,← ker]
  rw [← ker] at orth
  refine ⟨orbit_mem_complement sg _ sa gen orth _ t,?_⟩
  intro h
  exact nz ((selfAdjoint_semigroup_injective sg _ sa gen t) (h.trans (map_zero _).symm))

theorem varies (i : ℕ × ℕ) (n : ℕ)
    (orth : champion B z i n i ∈ (ℂ ∙ (B.ω (cell i)))ᗮ)
    (nz : champion B z i n i ≠ 0) :
    ∃ x y, profile B z i n x ≠ profile B z i n y := by
  obtain ⟨ortho,nonzero⟩ := hot_live B z i n orth nz
  by_contra! fixed
  let c := profile B z i n 1
  have e : wave B i * profile B z i n = c • wave B i := by
    ext x
    rw [ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,fixed x 1,mul_comm]
  have eq : chosen B z i n = c • B.ω (cell i) := by
    apply Subtype.ext
    rw [profile_eq,e,map_smul,Submodule.coe_smul_of_tower,B.vac]
  have mem : chosen B z i n ∈ (ℂ ∙ B.ω (cell i)) :=
    eq.symm ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  exact nonzero (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal mem ortho))

theorem one_positive_turn (i : ℕ × ℕ) (n : ℕ)
    (orth : champion B z i n i ∈ (ℂ ∙ (B.ω (cell i)))ᗮ)
    (nz : champion B z i n i ≠ 0) {b : ℝ} (hb : 0 < b) :
    ∃ (e : Edge i) (g : SU 2),
      let h := Function.update (1 : Config i) e g
      Size π₂ g b ∧ 0 < changeAt B z i n h ∧
        changeAt B z i n h ^2 ≤ (1+exp (9*(beta u i * b^2)))^2 * measured B z i n := by
  let : ConnectedSpace (SU 2) := YM.Spin130.connected
  obtain ⟨e,g,r,ok,energy,ne⟩ := obtain_link π₂ hπ₂ _
    (varies B z i n orth nz) hb
  refine ⟨e,g,?_⟩
  intro h
  have u₀ := (ok e).2
  rw [Function.update_self] at u₀
  have bound : r e ≤ b := by
    apply le_of_sq_le_sq _ hb.le
    rw [← energy]
    exact Finset.single_le_sum (f:=fun j => (r j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ e)
  exact ⟨fun x => (u₀ x).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg x)),
    positive (law i) _ _ (B.d (cell i)).pos ne,
    lower B z i n ok (by rw [energy])⟩

/-- A positive rate for this particular round and lattice. -/
theorem finite_rate (i : ℕ × ℕ) (n : ℕ)
    (orth : champion B z i n i ∈ (ℂ ∙ (B.ω (cell i)))ᗮ)
    (nz : champion B z i n i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ Here B z i n t := by
  obtain ⟨_,_,_,pos,bd⟩ := one_positive_turn B z i n orth nz (show (0:ℝ)<1 by norm_num)
  have m := pos_of_mul_pos_right ((sq_pos_of_pos pos).trans_le bd) (sq_nonneg _)
  have p := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (B.spacing_pos (cell i)))
    (sq_pos_of_pos (norm_pos_iff.mpr (hot_live B z i n orth nz).2))
  let t := measured B z i n / (2*mesh A i*‖chosen B z i n‖^2)
  refine ⟨t,div_pos m p,?_⟩
  have e : t*(2*mesh A i*‖chosen B z i n‖^2) = measured B z i n :=
    div_mul_cancel₀ _ p.ne'
  change 2*(1-exp (-t*mesh A i))*‖chosen B z i n‖^2 ≤ measured B z i n
  rw [← e]
  linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t*mesh A i))
    (sq_nonneg ‖chosen B z i n‖)]

#print axioms hot_live
#print axioms varies
#print axioms one_positive_turn
#print axioms finite_rate
end BothTurns
