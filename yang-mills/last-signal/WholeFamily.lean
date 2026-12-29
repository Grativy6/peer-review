import Cooling

open Set Filter Real YM.PhysicalTime YM.OperatorForm YM.Mosco YM.LocalGap
open scoped Topology InnerProductSpace
noncomputable section
namespace LastSignal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
local notation "S" => heatFlow D sa nn
variable (x : ℕ → H) (Ω : H) (unit : ‖Ω‖ = 1) (inv : Ω ∈ D.ker)
    (total : closure (↑(Submodule.span ℂ (range x)) : Set H) = ↑(ℂ ∙ Ω)ᗮ)
    (live : ∃ i, x i ≠ 0)
local notation "F" => (fun i => score D sa nn (x i))

include unit inv total live in
theorem all_iff (m : ℝ) (hm : 0 < m) :
    ContinuumSpectralConclusion D sa S Ω m ↔ ∀ i, Caps (F i) (q m) := by
  have mem (i) : x i ∈ (ℂ ∙ Ω)ᗮ := by
    change x i ∈ (↑(ℂ ∙ Ω)ᗮ : Set H)
    rw [← total]
    exact subset_closure (Submodule.subset_span (mem_range_self i))
  constructor
  · intro gap i
    have orth : x i ∈ D.kerᗮ := by rw [gap.2.1]; exact mem i
    obtain ⟨law,gen⟩ := heat_laws D sa nn
    apply (cap_iff D sa nn (x i) m).mpr
    intro n
    rw [read,read,pow_succ' (S 1) (n+1),mul_apply_eq_comp]
    have v : ((S 1)^(n+1)) (x i) ∈ D.kerᗮ := by
      rw [(ShortTime.heat_law D sa nn).unit]
      exact orbit_mem_complement law D sa gen orth _ (by positivity)
    have b := (centeredDecay_iff D sa m).mp gap.2.2.1.2.2.2 1 zero_le_one _ v
    rw [mul_one] at b
    simpa only [mul_pow,q] using pow_le_pow_left₀ (norm_nonneg _) b 2
  · intro caps
    have decay : ∀ y ∈ range x, ∀ t, 0 ≤ t →
        YM.LocalGap.diagonal D sa nn y t ≤ ‖y‖^2*Real.exp (-m*t) := by
      rintro _ ⟨i,rfl⟩
      exact individual D sa nn (x i) hm (caps i)
    obtain ⟨ker,sep⟩ := vacuum_complement_core D sa nn m hm Ω inv _ total
      (span_decay D sa nn _ m decay)
    have b := (spectrum_iff_operatorDomain D sa nn m hm).mp sep
    have g : PhysicalGap D sa S m := ⟨b,
      (spectrum_and_inverse_of_operatorDomain_bound D sa m hm b).1,
      sep,(heat_gap_equivalences D sa nn m hm).2.1.mp sep⟩
    refine ⟨YM.Doob.rank_one_projection Ω unit D sa ker,ker,g,
      physical_threshold_of_nonidentity_projection D sa m hm b ?_⟩
    obtain ⟨i,h⟩ := live
    intro full
    have orth : x i ∈ D.kerᗮ := by rw [ker]; exact mem i
    have z := kernelProjection_eq_zero_of_mem_orthogonal D sa orth
    rw [full] at z
    exact h z

include unit inv total live in
theorem whole (m : ℝ) (hm : 0 < m) {ask keep : ℕ → ℕ} {K : ℝ} {e noise : ℕ → ℝ}
    (s : Screen F ask keep K e) (fine : Small e (q m))
    (pos : ∀ n, 0 ≤ noise n) (small : Small noise (q m)) :
    ContinuumSpectralConclusion D sa S Ω m ↔
      ∃ᶠ n in atTop, Pass F keep (q m) noise n :=
  (all_iff D sa nn x Ω unit inv total live m hm).trans
    (replay_iff (fun i => shape D sa nn (x i)) s (q_pos m) fine pos small)

include unit inv total live in
theorem last_signal (m : ℝ) (hm : 0 < m) :
    ContinuumSpectralConclusion D sa S Ω m ↔
      ∃ᶠ n in atTop, let v := x (choose circuit F 1 n)
                     2*(1-q m)*raw D sa nn v n ≤
                       2*(raw D sa nn v n - raw D sa nn v (n+1)) := by
  have z := vanishing_error (q_pos m)
  rw [whole D sa nn x Ω unit inv total live m hm
    (exact_screen F (fun i => shape D sa nn (x i))) z (fun _ => le_rfl) z]
  apply frequently_congr
  filter_upwards with n
  simp only [Pass,score,add_zero,← mul_div_assoc,
    div_le_div_iff_of_pos_right (base_pos D sa nn _)]
  constructor <;> intro h <;> linarith only [h]

#print axioms all_iff
#print axioms whole
#print axioms last_signal
end LastSignal

