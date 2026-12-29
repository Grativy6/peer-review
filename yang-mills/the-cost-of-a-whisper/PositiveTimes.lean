import ResidualCriterion

/-!
Two strictly positive separations, with the ceiling in Appendix U.
There is no convergence assumption for the unheated norms.
-/
open Filter Set YM.Wilson YM.Mosco YM.OperatorForm YM.PhysicalTime
open scoped Topology InnerProductSpace
noncomputable section
namespace Later

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) (v : H)

theorem cancel {b : ℝ} (hb : 0 ≤ b)
    (cap : ‖R v‖^2 ≤ (inner ℂ v (R v)).re * b) :
    (inner ℂ v (R v)).re ≤ ‖v‖^2 * b := by
  have c := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) v (R v))
  have d := cap.trans (mul_le_mul_of_nonneg_right c hb)
  have k : ‖R v‖ ≤ ‖v‖*b := by
    by_cases e : ‖R v‖ = 0
    · rw [e]
      exact mul_nonneg (norm_nonneg _) hb
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm e))
    linarith only [d]
  exact c.trans ((mul_le_mul_of_nonneg_left k (norm_nonneg v)).trans_eq (by ring))

variable {X : Type*} [AddCommGroup X] [Module ℂ X]
    (p : PositiveForm X) (L : ℝ → X →ₗ[ℂ] X) (o : X)
    (D : p.Space →ₗ.[ℂ] p.Space) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
    (unit : p.q o o = 1) (ker : D.ker = ℂ ∙ p.insert o)
    (act : ∀ t, 0 ≤ t → ∀ y, heatFlow D sa nn t (p.insert y) = p.insert (L t y))

include unit ker act in
set_option maxHeartbeats 2800000 in
theorem two (A : Set X) (dense : p.FormDense A) (m : ℝ) (hm : 0 < m)
    (live : ∃ x : X, 0 < p.connectedValue L o x 1) :
    ContinuumSpectralConclusion D sa (heatFlow D sa nn) (p.insert o) m ↔
      ∀ x ∈ A, p.connectedValue L o x 2 ≤ p.connectedValue L o x 1 * Real.exp (-m) := by
  let c := fun x => p.insert x - kernelProjection D sa (p.insert x)
  let S := heatFlow D sa nn
  obtain ⟨sg,gen⟩ := heat_laws D sa nn
  have law := ShortTime.heat_law D sa nn
  have val := PhysicalCap.centering p L o D sa nn unit ker act
  have id0 (x) : p.connectedValue L o x 0 = ‖c x‖^2 := by
    rw [val _ _ le_rfl,sg.zero_apply]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) (c x)).symm
  have id2 (x) : p.connectedValue L o x 2 = ‖S 1 (c x)‖^2 := by
    rw [val _ _ (by norm_num),PhysicalCap.half law _ _ (by norm_num),show (2:ℝ)/2 = 1 by norm_num]
  constructor
  · intro gap x _
    have hx : c x ∈ D.kerᗮ := sub_kernelProjection_mem_orthogonal D sa _
    have h := (centeredDecay_iff D sa m).mp gap.2.2.1.2.2.2 (1/2) (by norm_num) _
      (orbit_mem_complement sg D sa gen hx (1/2) (by norm_num))
    rw [← sg.add_apply _ (by norm_num) _ (by norm_num),add_halves] at h
    have b := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(-m*(1/2)) = -m by norm_num;ring,mul_comm] at b
    rw [id2,val _ _ zero_le_one,PhysicalCap.half law _ _ zero_le_one]
    exact b
  · intro cap
    apply PhysicalCap.one p L o D sa nn unit ker act A dense m hm
    · intro x hx
      have b := cap x hx
      rw [id2,val _ _ zero_le_one] at b
      rw [val _ _ zero_le_one,id0]
      exact cancel (S 1) (c x) (Real.exp_pos _).le b
    obtain ⟨x,hx⟩ := live
    rw [val _ _ zero_le_one] at hx
    have h : c x ≠ 0 := by
      intro f
      change 0 < (inner ℂ (c x) (S 1 (c x))).re at hx
      rw [f,inner_zero_left,Complex.zero_re] at hx
      exact lt_irrefl _ hx
    exact ⟨x,by rw [id0]; exact sq_pos_of_pos (norm_pos_iff.mpr h)⟩

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    (T : ∀ i, V i →L[ℂ] V i) (a : ℕ → ℝ)

def read (z : ∀ i, V i) (t : ℝ) (i : ℕ) :=
  (inner ℂ (z i) ((T i ^ ⌈t / a i⌉₊) (z i))).re

def Test (A : Set X) (z y : X → ∀ i, V i) (m : ℝ) : Prop :=
  ∀ x ∈ A, ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop,
    read T a (y x) 2 i ≤ read T a (z x) 1 i * Real.exp (-m) + ε

variable [∀ i, CompleteSpace (V i)] (ha : ∀ i, 0 < a i) (az : Tendsto a atTop (𝓝 0))
    (phys : ∀ i, ∃ ω : V i, ∃ H : V i →ₗ.[ℂ] V i, VacuumHamiltonian (T i) (a i) ω H)

include ha phys az in
theorem replace (z y : ∀ i, V i) {c : ℝ} (obs : Tendsto (read T a z 2) atTop (𝓝 c))
    (quiet : Tendsto (fun i => ‖T i (z i-y i)‖) atTop (𝓝 0)) :
    Tendsto (read T a y 2) atTop (𝓝 c) := by
  have pos (v : ∀ i, V i) (i : ℕ) : 0 ≤ read T a v 2 i := by
    obtain ⟨B,h⟩ := ResidualSample.factor (T i) (ha i) (phys i) ⌈2/a i⌉₊
    exact (sq_nonneg ‖B (v i)‖).trans_eq (h (v i)).symm
  have cp := ge_of_tendsto obs (Eventually.of_forall (pos z))
  have close : Tendsto (fun i => Real.sqrt (read T a z 2 i) -
      Real.sqrt (read T a y 2 i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ quiet
    filter_upwards [az.eventually (gt_mem_nhds zero_lt_one)] with i h
    have hn : 2 ≤ ⌈2 / a i⌉₊ := by
      have b := Nat.ceil_mono (show (2:ℝ) ≤ 2 / a i from (le_div_iff₀ (ha i)).mpr (by linarith))
      norm_num at b
      exact b
    exact ResidualSample.remove (T i) (ha i) (phys i) _ hn (z i) (y i)
  have sq := (obs.sqrt.sub close).pow 2
  simpa only [sub_sub_cancel,sub_zero,fun i => Real.sq_sqrt (pos y i),Real.sq_sqrt cp] using sq

include unit ker act ha az phys in
theorem criterion (A : Set X) (dense : p.FormDense A) (z y : X → ∀ i, V i)
    (one : ∀ x ∈ A, Tendsto (read T a (z x) 1) atTop (𝓝 (p.connectedValue L o x 1)))
    (twoTime : ∀ x ∈ A, Tendsto (read T a (z x) 2) atTop (𝓝 (p.connectedValue L o x 2)))
    (quiet : ∀ x ∈ A, Tendsto (fun i => ‖T i (z x i-y x i)‖) atTop (𝓝 0))
    (live : ∃ x : X, 0 < p.connectedValue L o x 1)
    (m : ℝ) (hm : 0 < m) :
    ContinuumSpectralConclusion D sa (heatFlow D sa nn) (p.insert o) m ↔ Test T a A z y m := by
  rw [two p L o D sa nn unit ker act A dense m hm live]
  unfold Test
  exact forall_congr' fun x => forall_congr' fun hx =>
    ResidualSample.sparse_iff (replace T a ha az phys _ _ (twoTime x hx) (quiet x hx))
      ((one x hx).mul_const (Real.exp (-m)))

omit [AddCommGroup X] [Module ℂ X] [∀ i, CompleteSpace (V i)] in
theorem failure (A : Set X) (z y : X → ∀ i, V i) (m : ℝ) (h : ¬ Test T a A z y m) :
    ∃ x ∈ A, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop,
      read T a (z x) 1 i * Real.exp (-m) + ε < read T a (y x) 2 i := by
  unfold Test at h
  push Not at h
  exact h

include ha phys az in
theorem price (z : ∀ i, V i) {s : ℝ} (hs : 0 < s)
    (obs : Tendsto (read T a z 1) atTop (𝓝 s)) :
    ∀ᶠ i in atTop, Real.sqrt (s/2) ≤ ‖T i (z i)‖ := by
  filter_upwards [az.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    obs.eventually (lt_mem_nhds (show s/2 < s by linarith))] with i h large
  have n : 2 ≤ ⌈1 / a i⌉₊ := by
    have b := Nat.ceil_mono (show (2:ℝ) ≤ 1 / a i from (le_div_iff₀ (ha i)).mpr (by linarith))
    norm_num at b
    simpa using b
  obtain ⟨ω,H,hp⟩ := phys i
  obtain ⟨sym,con⟩ := ProbeBridge.symm_norm (T i) H ω (ha i) hp
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,large.le.trans
    (WitnessPrice.after_two (T i) sym con (z i) _ n)⟩

#print axioms failure
#print axioms price
#print axioms cancel
#print axioms two
#print axioms replace
#print axioms criterion
end Later

