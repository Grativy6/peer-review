import LongTest
/-!
A uniformly bounded two-slice budget cannot move a live probe in
a full stationary slab. The correct scale in a sufficient test
is longer by a square root of the inverse mesh.
-/
open Filter Set Refresh Real YM.Wilson YM.PhysicalTime TurnBack
open scoped Topology InnerProductSpace
noncomputable section
namespace LongClock

theorem short_clock {a β s τ : ℝ} (ha : 0 < a) (hb : 0 < β)
    (short : a*β*s^2 ≤ τ) : a*√β*s ≤ √(a*τ) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  have t : 0 ≤ τ := le_trans (by positivity) short
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt hb.le]
  linarith only [mul_le_mul_of_nonneg_left short ha.le]

variable {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]
    (T : ∀ i, V i →L[ℂ] V i) (a β : ι → ℝ) (v : ∀ i, V i)
    (ha : ∀ i, 0 < a i) (az : Tendsto a l (𝓝 0))
    (law : ∀ i, ∃ ω : V i, ∃ H : V i →ₗ.[ℂ] V i, VacuumHamiltonian (T i) (a i) ω H)
    {u w : ℝ} (hw : 0 < w) (one : Tendsto (sample T a v 1) l (𝓝 u))
    (two : Tendsto (sample T a v 2) l (𝓝 w))

include ha az law hw one two

theorem too_short (τ : ℝ) {δ : ℝ} (positive : 0 < δ) :
    ∀ᶠ i in l, ∀ {J K L : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
      [CompleteSpace J] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
      [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] (s D : ℝ),
      Slab (T i) (v i) J K L (a i) (β i) s D →
      a i*β i*s^2 ≤ τ → D < δ * mass (T i) (v i) (a i) := by
  obtain ⟨M,R⟩ := live T a v ha az law hw one two
  have tiny : Tendsto (fun i => (64*a i+16*√(a i*τ))*sample T a v 1 i) l (𝓝 0) := by
    simpa using ((az.const_mul 64).add ((az.mul_const τ).sqrt.const_mul 16)).mul one
  filter_upwards [R,tiny.eventually_lt (M.const_mul δ) (mul_pos positive hw)] with i h small
  intro J K L _ _ _ _ _ _ _ _ _ s D slab price
  have e := (bound _ _ (ha i) (law i) slab h).2.2
  obtain ⟨_,_,_,_,rec,_⟩ := slab
  have q := short_clock (ha i) rec.coupling price
  have p : 0 ≤ returnAt (T i) (v i) (k (a i)) := (returns _ _ (ha i) (law i)).pos _
  rw [sample,Nat.cast_one] at small
  apply e.trans_lt
  apply lt_of_le_of_lt _ small
  exact mul_le_mul_of_nonneg_right (by linarith only [q]) p

variable (J K L : ι → Type*) [∀ i, NormedAddCommGroup (J i)]
    [∀ i, InnerProductSpace ℝ (J i)] [∀ i, CompleteSpace (J i)]
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)] [∀ i, CompleteSpace (K i)]
    [∀ i, NormedAddCommGroup (L i)] [∀ i, InnerProductSpace ℝ (L i)] [∀ i, CompleteSpace (L i)]

theorem longer {m δ R : ℝ} (hm : 0 < m) (room : 16*m*R < δ)
    (moved : ∃ᶠ i in l, ∃ s D, Slab (T i) (v i) (J i) (K i) (L i) (a i) (β i) s D ∧
      a i*√(β i)*s ≤ R ∧ δ * mass (T i) (v i) (a i) ≤ D) :
    w ≤ u * exp (-m) := by
  have b : Tendsto (fun i => m*(64*a i+16*R)) l (𝓝 (16*m*R)) := by
    simpa only [mul_zero,zero_add,show m*(16*R)=16*m*R by ring]
      using (((az.const_mul 64).add_const (16*R)).const_mul m)
  have lim : Tendsto (fun i => exp (-m*(1-a i))) l (𝓝 (exp (-m))) := by
    simpa using ((az.const_sub 1).const_mul (-m)).rexp
  apply le_of_tendsto_of_tendsto_of_frequently two (one.mul lim)
  apply (moved.and_eventually ((live T a v ha az law hw one two).2.and
    (b.eventually (gt_mem_nhds room)))).mono
  rintro i ⟨⟨s,D,slab,time,jump⟩,hr,hb⟩
  have e := (bound _ _ (ha i) (law i) slab hr).2.1
  have c := to_cap slab.1 (sq_nonneg _) e jump
    (show m*(64*a i+16*(a i*√(β i)*s)) ≤ δ by
      linarith only [hb,mul_le_mul_of_nonneg_left time hm.le])
  simp only [sample,Nat.cast_one,Nat.cast_ofNat]
  exact PairedRate.late_cap (T i) (v i) (ha i) hm (law i) c

#print axioms short_clock
#print axioms too_short
#print axioms longer
end LongClock

