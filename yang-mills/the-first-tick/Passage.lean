import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! Monotonicity in lattice lag extends comparison on a finite window
to absolute comparison on the entire half-line. -/
namespace Passage

def Fades (M : ℕ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, M k < ε

def Fixed (R : ℕ → ℕ → ℝ) (M : ℕ → ℝ) : Prop :=
  ∀ k, ∀ ε > (0 : ℝ), ∃ I : ℕ, ∀ i ≥ I, |R i k - M k| < ε

theorem window (r M : ℕ → ℝ) (K : ℕ) (e b : ℝ)
    (hr : ∀ k, 0 ≤ r k) (hm : ∀ k, 0 ≤ M k)
    (dr : Antitone r) (dm : Antitone M) (he : 0 ≤ e) (hb : 0 ≤ b)
    (front : ∀ k ≤ K, |r k - M k| ≤ e) (edge : M K ≤ b) :
    (∀ k, |r k - M k| ≤ e+b) ∧ (∀ k ≥ K, 0 ≤ r k ∧ r k ≤ e+b) := by
  have tail (k : ℕ) (h : K ≤ k) : 0 ≤ r k ∧ r k ≤ e+b :=
    ⟨hr k, (dr h).trans (by linarith [(abs_le.mp (front K le_rfl)).2])⟩
  refine ⟨fun k => ?_,tail⟩
  rcases le_total k K with h|h
  · exact (front k h).trans (le_add_of_nonneg_right hb)
  · apply abs_le.mpr
    constructor <;> linarith [hm k, dm h, (tail k h).1, (tail k h).2]

theorem finite_window (R : ℕ → ℕ → ℝ) (M : ℕ → ℝ) (fixed : Fixed R M)
    (K : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ I : ℕ, ∀ i ≥ I, ∀ k ≤ K, |R i k - M k| ≤ e := by
  induction K with
  | zero =>
    obtain ⟨I, hi⟩ := fixed 0 e he
    exact ⟨I,fun i h k hk => (show k = 0 by omega) ▸ (hi i h).le⟩
  | succ K ih =>
    obtain ⟨I, hi⟩ := ih
    obtain ⟨J, hj⟩ := fixed (K+1) e he
    refine ⟨max I J,fun i h k hk => ?_⟩
    rcases (Nat.le_succ_iff.mp hk) with a|a
    · exact hi i ((le_max_left _ _).trans h) k a
    · subst k; exact (hj i ((le_max_right _ _).trans h)).le

variable (R : ℕ → ℕ → ℝ) (M : ℕ → ℝ)
    (hr : ∀ i k, 0 ≤ R i k) (hm : ∀ k, 0 ≤ M k)
    (dr : ∀ i, Antitone (R i)) (dm : Antitone M)
    (fixed : Fixed R M) (fades : Fades M)

include hr hm dr dm fixed fades in
theorem uniform :
    ∀ ε > (0 : ℝ), ∃ I : ℕ, ∀ i ≥ I, ∀ k, |R i k - M k| < ε := by
  intro ε hp
  have p : 0 < ε/3 := by linarith
  obtain ⟨K, hk⟩ := fades _ p
  obtain ⟨I, hi⟩ := finite_window R M fixed K _ p
  refine ⟨I,fun i h k => ?_⟩
  exact ((window _ _ K _ _ (hr i) hm (dr i) dm p.le p.le (hi i h)
    (hk K le_rfl).le).1 k).trans_lt (by linarith)

include hr hm dr dm fixed fades in
theorem moving (lag : ℕ → ℕ) (diverges : ∀ K : ℕ, ∃ I : ℕ, ∀ i ≥ I, K ≤ lag i) :
    ∀ ε > (0 : ℝ), ∃ I : ℕ, ∀ i ≥ I, 0 ≤ R i (lag i) ∧ R i (lag i) < ε := by
  intro ε hp
  obtain ⟨K, hk⟩ := fades _ (half_pos hp)
  obtain ⟨I, hi⟩ := uniform R M hr hm dr dm fixed fades _ (half_pos hp)
  obtain ⟨J, hj⟩ := diverges K
  refine ⟨max I J,fun i h => ⟨hr _ _,?_⟩⟩
  have a := (abs_lt.mp (hi i ((le_max_left _ _).trans h) (lag i))).2
  linarith [hk _ (hj i ((le_max_right _ _).trans h))]

include fixed in
theorem first_tick (start : ∀ i, R i 0 = 1) (low : M 1 < 1/2) :
    ∃ I : ℕ, ∀ i ≥ I, R i 1 < 1/2 ∧ (∀ k < 1, 1/2 < R i k) := by
  obtain ⟨I, hi⟩ := fixed 1 _ (sub_pos.mpr low)
  refine ⟨I, fun i h => ⟨?_,?_⟩⟩
  · linarith [(abs_lt.mp (hi i h)).2]
  · intro k hk
    rw [show k = 0 by omega, start]
    norm_num

#print axioms window
#print axioms finite_window
#print axioms uniform
#print axioms moving
#print axioms first_tick
end Passage
