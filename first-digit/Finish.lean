import Bridge

/-! Link the closed radius test to the actual infinite continuation
problem. The prefix is common; extensions can depend on the point. -/
noncomputable section
open Filter Topology Finset
namespace Tail

def Finishes (w : ℕ → Bool) (n : ℕ) (x : ℝ) :=
  ∃ v, (∀ i < n, v i = w i) ∧ Tendsto (center v) atTop (𝓝 x)

def extend (w v : ℕ → Bool) (k i : ℕ) := if i < k then w i else v (i-k)

theorem agree {v w : ℕ → Bool} {k : ℕ} (h : ∀ i < k, v i = w i) :
    center v k = center w k :=
  sum_congr rfl fun i hi => congrArg (delta i) (h i (mem_range.mp hi))

theorem split_at (w v : ℕ → Bool) (k m : ℕ) :
    center (extend w v k) (m+k) = center w k + scale k * center v m := by
  induction m with
  | zero =>
    rw [zero_add,agree (v:=extend w v k) (w:=w) (fun i hi => if_pos hi)]
    simp [center]
  | succ m ih =>
    have bitEq : extend w v k (m+k) = v m := by simp [extend]
    have size : scale (m+k+1) = scale k * scale (m+1) := by
      unfold scale
      rw [show m+k+1 = k+(m+1) by omega,pow_add]
    rw [show m.succ+k=m+k+1 by omega,center_step,ih,bitEq,center_step]
    simp only [delta,size]
    split <;> ring

theorem finish_iff (w : ℕ → Bool) (k : ℕ) (x : ℝ) :
    Finishes w k x ↔ |x-center w k| ≤ 2*scale k := by
  constructor
  · rintro ⟨v,eq,h⟩
    rw [← agree eq]
    exact necessary h k
  · intro h
    have hp := scale_pos k
    have h' : |(x-center w k)/scale k| ≤ 2 := by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp];exact h
    obtain ⟨v,hv⟩ := expansion _ h'
    refine ⟨extend w v k,fun _ hi => if_pos hi,?_⟩
    have hn := (hv.const_mul (scale k)).const_add (center w k)
    rw [mul_div_cancel₀ _ hp.ne',add_sub_cancel] at hn
    rw [← tendsto_add_atTop_iff_nat k]
    simpa only [split_at] using hn

def Commits (k : ℕ) (width : ℝ) :=
  ∀ l r : ℝ, -2 ≤ l → l ≤ r → r ≤ 2 → r-l ≤ width →
    ∃ w, ∀ x : ℝ, l ≤ x → x ≤ r → Finishes w k x

theorem safe_block (k : ℕ) (hk : 0 < k) (width : ℝ) :
    Commits k width ↔ width ≤ 2*scale k := by
  rw [← block_iff k hk width]
  constructor
  · intro h l r a b c d
    obtain ⟨w,f⟩ := h l r a b c d
    exact ⟨w,(finish_iff w k l).mp (f _ le_rfl b),(finish_iff w k r).mp (f _ b le_rfl)⟩
  · intro h l r a b c d
    obtain ⟨w,hl,hr⟩ := h l r a b c d
    refine ⟨w,?_⟩
    intro x h1 h2
    rw [finish_iff,abs_le]
    constructor <;> linarith [(abs_le.mp hl).1,(abs_le.mp hr).2]

theorem at_100 : Commits 174 ((1/2:ℝ)^101) ∧ ¬ Commits 175 ((1/2:ℝ)^101) := by
  rw [safe_block 174 (by decide),safe_block 175 (by decide),
      ← block_iff 174 (by decide),← block_iff 175 (by decide)]
  exact hundred

theorem arbitrarily_late (k : ℕ) :
    ∃ w, Finishes w k (1/2) ∧
      ∃ x y, x < (1/2 : ℝ) ∧ 1/2 < y ∧ Finishes w k x ∧ Finishes w k y := by
  let t := scale (k+1)
  have pos : 0 < t := scale_pos _
  have le : t ≤ 1 := by simpa [t, scale] using (scale_down (Nat.zero_le (k+1)))
  have h := (safe_block (k+1) (by omega) (2*t)).mpr le_rfl
  obtain ⟨w,f⟩ := h (1/2-t) (1/2+t) (by linarith) (by linarith) (by linarith) (by linarith)
  have shorten (z : ℝ) (l : 1/2-t ≤ z) (r : z ≤ 1/2+t) : Finishes w k z := by
    obtain ⟨v,hv,h⟩ := f z l r
    exact ⟨v,fun i hi => hv i (by omega),h⟩
  exact ⟨w,shorten _ (by linarith) (by linarith), 1/2-t,1/2+t,by linarith,by linarith,
    shorten _ le_rfl (by linarith), shorten _ (by linarith) le_rfl⟩

#print axioms finish_iff
#print axioms safe_block
#print axioms at_100
#print axioms arbitrarily_late
end Tail
