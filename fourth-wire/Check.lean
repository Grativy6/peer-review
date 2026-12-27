import Control

/-! Small downstream clients. In particular the blind case and the
two-mix recovery theorem refer to the same balanced-risk target. -/
open Voter Voter.Bench

example (p e : ℝ) : risk (product p p p e) = e+(1-2*e)*(3*p^2-2*p^3) :=
  equation_nine p e

example (e : ℝ) (h : 0 ≤ e) (le : e ≤ 1/2) :
    (∃ p, 0 ≤ p ∧ p < (1:ℝ)/2 ∧ formula p e < p) ↔ e < 1/6 := one_sixth h le

example : formula (1/4) (1/8) < 1/4 ∧ ¬ Assured (1/4) (1/8) := by
  have h := two_cutoffs (e:=1/8) (by norm_num) (by norm_num)
  exact ⟨h.1.mpr (by norm_num),fun a => (by norm_num : ¬(1:ℝ)/8 < 3/28) (h.2.mp a)⟩

example (s w : Table) (h : Same s w) :
    risk s = risk w ↔ s true true true true = w true true true true := h.repair

example : Same (deck 0) (deck 1) := silent.2.2.1

example : readout (1/2) (deck 0) = readout (1/2) (deck 1) := silent.2.2.2.1

example (r : ℝ) :
    (∃ w, Eligible w ∧ risk w = r) ↔ 30/128 ≤ r ∧ r ≤ 34/128 := exact_range r

example : rate counter (1/4) (deck 0) = 66/128 ∧ rate counter (1/4) (deck 1) = 70/128 := by
  rw [signal,signal];norm_num

example (b : ℝ) (h : b ≠ 1/2) (s w : Table) (k : Same s w) :
    rate counter b s = rate counter b w ↔ s = w := k.one_counter h

example (f : Table) (h : Bounded f) :
    |contrast f| = 8 ↔ f = counter ∨ f = complement counter := (unique_counter h).2

example (b : ℝ) (l : 0 ≤ b) (u : b ≤ 1) :
    ¬ ∃ read : Table → Prop, ∀ s t, Eligible s → Eligible t →
      (read (mix b s t) ↔ target s t < 1/4) := no_single_reader l u

example (s t : Table) (ht : Law t) :
    target s t = 1/2 + score ones (mix (1/4) s t) - score ones (mix (3/4) s t) :=
  plain_repair ht

example (s t : Table) (hs : Eligible s) (ht : Eligible t) :
    target s t = 7/32 + (light (mix (1/4) s t) - light (mix (3/4) s t))/2 :=
  two_rates hs ht

example (s t u v : Table) (h : Same s u) (j : Same t v) (b : ℝ) (f : Table)
    (hf : Bounded f) : |score f (mix b s t) - score f (mix b u v)| ≤
    |light (mix b s t) - light (mix b u v)| := strongest h j hf b
