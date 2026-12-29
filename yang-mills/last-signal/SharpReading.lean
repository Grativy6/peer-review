import WholeFamily
/-!
One trajectory measures the sharp common fraction. The winning
label may change infinitely often. For the displayed ratio a 0/0
entry contributes 0, just as it imposes no upper-cap restriction.
-/
open Set Filter Real YM.PhysicalTime YM.OperatorForm YM.Mosco YM.LocalGap
open scoped Topology InnerProductSpace
noncomputable section
namespace LastSignal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
local notation "S" => heatFlow D sa nn

section Scores
variable {f : ℕ → ℕ → ℝ} (h : ∀ i, Shape (f i)) {ask keep : ℕ → ℕ}
    {K : ℝ} {e : ℕ → ℝ} (s : Screen f ask keep K e)
def ratio (f : ℕ → ℕ → ℝ) (i n : ℕ) := f i (n+1)/f i n
def edge (f : ℕ → ℕ → ℝ) := ⨆ p : ℕ × ℕ, ratio f p.1 p.2
def reading (f : ℕ → ℕ → ℝ) (keep : ℕ → ℕ) (n : ℕ) := ratio f (keep n) n

include h
theorem ratio_iff (i n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ratio f i n ≤ p ↔ f i (n+1) ≤ p*f i n := by
  unfold ratio
  rcases ((h i).pos n).eq_or_lt with z|u
  · have a := ((h i).pos (n+1)).antisymm ((h i).down (Nat.le_succ n) |>.trans z.ge)
    simp [← z,← a,hp]
  exact div_le_iff₀ u

theorem ceiling : edge f ≤ 1 := by
  apply ciSup_le
  rintro ⟨i,n⟩
  exact (ratio_iff h i n zero_le_one).mpr (by rw [one_mul];exact (h i).down (Nat.le_succ n))

theorem below (i n : ℕ) : ratio f i n ≤ edge f := by
  have high : BddAbove (range (fun p : ℕ × ℕ => ratio f p.1 p.2)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨⟨k,j⟩,rfl⟩
    exact (ratio_iff h k j zero_le_one).mpr (by rw [one_mul]; exact (h k).down (Nat.le_succ j))
  exact le_ciSup high (i,n)

theorem edge_iff {p : ℝ} (hp : 0 ≤ p) : edge f ≤ p ↔ ∀ i, Caps (f i) p := by
  constructor
  · exact fun le i n => (ratio_iff h i n hp).mp ((below h i n).trans le)
  · intro all
    apply ciSup_le
    exact fun t => (ratio_iff h t.1 t.2 hp).mpr (all _ _)

include s in
theorem sharp (fine : ∀ p : ℝ, 0 < p → Small e p) :
    Tendsto (reading f keep) atTop (𝓝 (edge f)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases neg : b < 0
    · exact Eventually.of_forall fun n =>
        neg.trans_le (div_nonneg ((h _).pos _) ((h _).pos _))
    obtain ⟨p,bp,pe⟩ := exists_between hb
    have hp := (le_of_not_gt neg).trans_lt bp
    have bad := mt (edge_iff h hp.le).mpr pe.not_ge
    filter_upwards [eventually_fails h s hp (fine p hp) bad (vanishing_error hp)] with n hn
    apply bp.trans
    apply lt_of_not_ge
    intro l
    apply hn
    rw [Pass,add_zero]
    exact (ratio_iff h _ _ hp.le).mp l
  exact fun _ hb => Eventually.of_forall fun n => (below h (keep n) n).trans_lt hb

include s in
theorem separation (fine : ∀ p : ℝ, 0 < p → Small e p) :
    Tendsto (fun n => 2*(1-reading f keep n)) atTop (𝓝 (2*(1-edge f))) :=
  (tendsto_const_nhds.sub (sharp h s fine)).const_mul _
end Scores

variable (x : ℕ → H) (Ω : H) (unit : ‖Ω‖ = 1) (inv : Ω ∈ D.ker)
    (total : closure (↑(Submodule.span ℂ (range x)) : Set H) = ↑(ℂ ∙ Ω)ᗮ)
    (live : ∃ i, x i ≠ 0)
local notation "F" => (fun i => score D sa nn (x i))

include unit inv total live in
theorem spectral_iff (m : ℝ) (hm : 0 < m) :
    ContinuumSpectralConclusion D sa S Ω m ↔ edge F ≤ q m :=
  (all_iff D sa nn x Ω unit inv total live m hm).trans
    (edge_iff (fun i => shape D sa nn (x i)) (q_pos m).le).symm

include unit inv total live in
theorem positive_iff :
    (∃ m : ℝ, 0 < m ∧ ContinuumSpectralConclusion D sa S Ω m) ↔ 0 < 2*(1-edge F) := by
  constructor
  · rintro ⟨m,hm,gap⟩
    have b := (spectral_iff D sa nn x Ω unit inv total live m hm).mp gap
    have u : q m < 1 := by
      rw [q,sq,← exp_add,exp_lt_one_iff]
      linarith
    linarith only [b,u]
  · intro sep
    have lt : edge F < q 0 := by simp only [q,neg_zero,exp_zero,one_pow]; linarith
    have ct : Continuous q := by unfold q; fun_prop
    have hh : ∀ᶠ m in 𝓝[>] (0:ℝ), 0 < m := self_mem_nhdsWithin
    obtain ⟨m,l,r⟩ := (hh.and
      ((ct.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).eventually (lt_mem_nhds lt))).exists
    exact ⟨m,l,(spectral_iff D sa nn x Ω unit inv total live m l).mpr r.le⟩

#print axioms ratio_iff
#print axioms ceiling
#print axioms below
#print axioms edge_iff
#print axioms sharp
#print axioms separation
#print axioms spectral_iff
#print axioms positive_iff
end LastSignal

