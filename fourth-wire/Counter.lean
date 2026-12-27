import Readout

/-! Maximum change of one bounded statistic between machines with
the same triple tables. This optimizes an expectation gap, without
assuming that any finite sample is conclusive. -/
noncomputable section
namespace Voter

def Bounded (f : Table) := ∀ x y z q, 0 ≤ f x y z q ∧ f x y z q ≤ 1
def complement (f : Table) : Table := fun x y z q => 1 - f x y z q

theorem eight_max {g : Bool → Bool → Bool → ℝ} (h : ∀ x y z, g x y z ≤ 1) :
    eight g ≤ 8 ∧ (eight g = 8 → ∀ x y z, g x y z = 1) := by
  have h0 := h false false false
  have h1 := h false false true
  have h2 := h false true false
  have h3 := h false true true
  have h4 := h true false false
  have h5 := h true false true
  have h6 := h true true false
  have h7 := h true true true
  unfold eight
  constructor
  · linarith
  · intro he x y z
    cases x <;> cases y <;> cases z <;> linarith

theorem max_contrast {f : Table} (h : Bounded f) :
    contrast f ≤ 8 ∧ (contrast f = 8 ↔ f = counter) := by
  let g := fun x y z => f x y z (divided x y z) - f x y z (!(divided x y z))
  have ok : ∀ x y z, g x y z ≤ 1 := fun x y z =>
    (sub_le_self _ (h x y z _).1).trans (h x y z _).2
  refine ⟨(eight_max ok).1,?_,fun e => e.symm ▸ counter_contrast⟩
  intro e
  funext x y z q
  have v := (eight_max ok).2 e x y z
  unfold g at v
  have m := h x y z (divided x y z)
  have n := h x y z (!(divided x y z))
  unfold counter
  split
  · next he => rw [he];linarith
  · next he =>
    have he' : q = !(divided x y z) := by
      revert he
      cases q <;> cases divided x y z <;> decide
    rw [he'];linarith

theorem neg_contrast (f : Table) : contrast (complement f) = -contrast f := by
  unfold contrast complement eight
  ring

theorem flip_twice (f : Table) : complement (complement f) = f := by
  funext x y z q
  unfold complement;ring

theorem unique_counter {f : Table} (h : Bounded f) :
    |contrast f| ≤ 8 ∧ (|contrast f| = 8 ↔ f = counter ∨ f = complement counter) := by
  have hm : Bounded (complement f) := by
    intro x y z q
    unfold complement
    constructor <;> linarith [h x y z q]
  obtain ⟨lo,eq⟩ := max_contrast hm
  rw [neg_contrast] at lo eq
  refine ⟨abs_le.mpr ⟨by linarith,(max_contrast h).1⟩,?_⟩
  constructor
  · intro a
    rcases le_total 0 (contrast f) with pos|neg
    · rw [abs_of_nonneg pos] at a
      exact Or.inl ((max_contrast h).2.mp a)
    · rw [abs_of_nonpos neg] at a
      exact Or.inr ((flip_twice f).symm.trans (congrArg complement (eq.mp a)))
  · rintro (rfl|rfl) <;> norm_num [neg_contrast,counter_contrast]

theorem best_gap {s w : Table} (k : Same s w) {f : Table} (h : Bounded f) (b : ℝ) :
    |rate f b s-rate f b w| ≤ |rate counter b s-rate counter b w| := by
  rw [k.classify,change_rate,change_rate counter,counter_contrast,add_sub_cancel_left,
    add_sub_cancel_left,abs_mul,abs_mul (8:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 8)]
  exact mul_le_mul_of_nonneg_right (unique_counter h).1 (abs_nonneg _)

theorem unscaled_gap {s w : Table} (k : Same s w) {b : ℝ} (hb : b ≠ 1/2) :
    |risk s-risk w| = |rate counter b s-rate counter b w| / (2*|1-2*b|) := by
  have pos : 0 < |1-2*b| := abs_pos.mpr (by intro e;apply hb;linarith)
  rw [k.difference,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    eq_div_iff (mul_pos (by norm_num) pos).ne']
  ring

#print axioms max_contrast
#print axioms unique_counter
#print axioms best_gap
#print axioms unscaled_gap
end Voter
