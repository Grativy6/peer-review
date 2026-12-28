import Mathlib

/-!
Christopher D. Pang, BRRRT v2.0 §§5.1–5.3. Times are elapsed since the baseline.
A model time may differ from the first sampled hit. No empirical premise is assumed.
-/
noncomputable section
namespace Review18.Bracket
open Set

def hits (D : Set ℝ) (m : ℝ → ℝ) (b : ℝ) := {t | t ∈ D ∧ m t ≤ b}
def onset (D : Set ℝ) (m : ℝ → ℝ) (b : ℝ) := sInf (hits D m b)

variable {D : Set ℝ} {m : ℝ → ℝ} {a b u : ℝ}

theorem before_all (hm : AntitoneOn m D) (ha : a ∈ D) (above : b < m a) :
    ∀ t ∈ hits D m b, a < t := by
  rintro t ⟨ht,hb⟩
  exact lt_of_not_ge (fun h => (above.trans_le (hm ht ha h)).not_ge hb)

theorem low (hm : AntitoneOn m D) (ha : a ∈ D) (above : b < m a) :
    BddBelow (hits D m b) :=
  ⟨a, fun t ht => (before_all hm ha above t ht).le⟩

theorem closed_bracket (hm : AntitoneOn m D) (ha : a ∈ D) (above : b < m a)
    (hu : u ∈ D) (below : m u ≤ b) :
    onset D m b ∈ Icc a u := by
  have hit : u ∈ hits D m b := ⟨hu,below⟩
  exact ⟨le_csInf ⟨u,hit⟩ (fun t ht => (before_all hm ha above t ht).le),
    csInf_le (low hm ha above) hit⟩

theorem strict_iff (hm : AntitoneOn m D) (ha : a ∈ D) (above : b < m a)
    (hu : u ∈ D) (below : m u ≤ b) :
    a < onset D m b ↔ ∃ d > (0:ℝ), ∀ t ∈ D, a < t → t < a + d → b < m t := by
  constructor
  · intro h
    refine ⟨onset D m b - a, by linarith, ?_⟩
    intro t ht _ htd
    by_contra! hh
    have hst : onset D m b ≤ t := csInf_le (low hm ha above) ⟨ht, hh⟩
    linarith
  · rintro ⟨d,hd,hgap⟩
    have hu' : u ∈ hits D m b := ⟨hu,below⟩
    have lower : a + d ≤ onset D m b := by
      apply le_csInf ⟨u,hu'⟩
      rintro t ⟨ht,hb⟩
      have hat := before_all hm ha above t ⟨ht,hb⟩
      exact le_of_not_gt (fun h => (hgap t ht hat h).not_ge hb)
    linarith

theorem if_attained (hm : AntitoneOn m D) (ha : a ∈ D) (above : b < m a)
    (hu : u ∈ D) (below : m u ≤ b) (h : onset D m b ∈ hits D m b) :
    onset D m b ∈ Ioc a u :=
  ⟨before_all hm ha above _ h, (closed_bracket hm ha above hu below).2⟩

theorem if_right_continuous (hm : AntitoneOn m D) (ha : a ∈ D) (above : b < m a)
    (hu : u ∈ D) (below : m u ≤ b) (hc : ContinuousWithinAt m (D ∩ Ici a) a) :
    onset D m b ∈ Ioc a u := by
  refine ⟨(strict_iff hm ha above hu below).2 ?_, (closed_bracket hm ha above hu below).2⟩
  obtain ⟨d,hd,close⟩ := Metric.continuousWithinAt_iff.mp hc (m a - b) (by linarith)
  refine ⟨d,hd,?_⟩
  intro t ht hta htd
  have dist_lt : dist t a < d := by
    rw [Real.dist_eq, abs_of_pos (by linarith : 0 < t-a)]
    linarith
  have h := close (show t ∈ D ∩ Ici a from ⟨ht,hta.le⟩) dist_lt
  rw [Real.dist_eq] at h
  linarith [(abs_lt.mp h).1]

/-- Every onset in the closed bracket is possible with identical samples,
    even among strictly decreasing positive functions on the model interval. -/
def curve (c t : ℝ) := if 1 < t ∧ c ≤ t then 2 - (t - 1)/2 else 4 - t
def window : Set ℝ := Icc 0 2

theorem same_samples (c : ℝ) (hc : c ∈ Icc (1:ℝ) 2) :
    curve c 0 = 4 ∧ curve c 1 = 3 ∧ curve c 2 = 3/2 := by
  norm_num [curve, hc.2]

theorem positive (c : ℝ) : ∀ t ∈ window, 0 < curve c t := by
  rintro t ⟨_,ht⟩
  unfold curve
  split <;> linarith

theorem decreasing (c : ℝ) : StrictAntiOn (curve c) window := by
  intro s hs t ht h
  have hx : s ≤ 2 := hs.2
  unfold curve
  split_ifs with h1 h2 h3
  · linarith
  · linarith [h1.1]
  · exact False.elim (h1 ⟨h3.1.trans h, h3.2.trans h.le⟩)
  · linarith

theorem exact_onset (c : ℝ) (hc : c ∈ Icc (1:ℝ) 2) :
    onset window (curve c) 2 = c := by
  have inc : ∀ t ∈ Ioc c (2:ℝ), t ∈ hits window (curve c) 2 := by
    rintro t ⟨h,he⟩
    refine ⟨⟨by linarith [hc.1],he⟩,?_⟩
    rw [curve, if_pos ⟨hc.1.trans_lt h,h.le⟩]
    linarith [hc.1]
  have hu : 2 ∈ hits window (curve c) 2 := by
    exact ⟨by norm_num [window], by linarith [(same_samples c hc).2.2]⟩
  have lb : ∀ t ∈ hits window (curve c) 2, c ≤ t := by
    rintro t ⟨_,h⟩
    by_contra! h'
    rw [curve, if_neg (fun g => h'.not_ge g.2)] at h
    linarith [hc.2]
  apply le_antisymm
  · have bd : BddBelow (hits window (curve c) 2) := ⟨c,fun t ht => lb t ht⟩
    have up : onset window (curve c) 2 ≤ 2 := csInf_le bd hu
    by_contra! hn
    have hit := inc ((c + onset window (curve c) 2) / 2) ⟨by linarith, by linarith⟩
    have ineq : onset window (curve c) 2 ≤ (c + onset window (curve c) 2) / 2 := csInf_le bd hit
    linarith
  · exact le_csInf ⟨2,hu⟩ lb

theorem lower_unattained :
    onset window (curve 1) 2 = 1 ∧ onset window (curve 1) 2 ∉ hits window (curve 1) 2 := by
  rw [exact_onset 1 (by norm_num)]
  norm_num [hits, curve]

theorem sampled (c : ℝ) (hc : c ∈ Icc (1:ℝ) 2) :
    onset {0,1,2} (curve c) 2 = 2 := by
  obtain ⟨h0,h1,h2⟩ := same_samples c hc
  have eq : hits {0,1,2} (curve c) 2 = {2} := by
    ext t
    simp only [hits, mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨(rfl | rfl | rfl),hh⟩ <;> first | rfl | linarith
    · rintro rfl
      exact ⟨Or.inr (Or.inr rfl),by linarith⟩
  simp [onset,eq]

#print axioms before_all
#print axioms low
#print axioms closed_bracket
#print axioms strict_iff
#print axioms if_attained
#print axioms if_right_continuous
#print axioms same_samples
#print axioms positive
#print axioms decreasing
#print axioms exact_onset
#print axioms lower_unattained
#print axioms sampled
end Review18.Bracket
