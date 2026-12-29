import PairedRate
/-!
A late step tests the whole prior history for nonnegative
log-convex returns. Scores may start at zero. No division by
a vanishing return is needed in the test.
-/
open Filter Real
open scoped Topology
noncomputable section
namespace LastSignal

structure Shape (f : ℕ → ℝ) : Prop where
  base : f 0 ≤ 1
  pos : ∀ n, 0 ≤ f n
  down : Antitone f
  square : ∀ n, f (n+1)^2 ≤ f n * f (n+2)

def Caps (f : ℕ → ℝ) (q : ℝ) := ∀ n, f (n+1) ≤ q*f n

/-- Errors smaller than every strictly larger base, eventually.
This includes constant multiples of q^n when q is positive. -/
def Small (e : ℕ → ℝ) (q : ℝ) :=
  ∀ b : ℝ, q < b → ∀ᶠ n : ℕ in atTop, e n ≤ b^n

theorem vanishing_error {q : ℝ} (hq : 0 < q) : Small (fun _ => 0) q :=
  fun _ h => Eventually.of_forall fun _ => (pow_pos (hq.trans h) _).le

theorem geometric {s t : ℝ} (hs : 0 < s) (lt : s < t) {a b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, a*s^n < b*t^n := by
  have ht := hs.trans lt
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs.le ht.le)
    ((div_lt_one ht).mpr lt)
  have p := h.const_mul a
  rw [mul_zero] at p
  filter_upwards [p.eventually (gt_mem_nhds hb)] with n hn
  rwa [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos ht _)] at hn

theorem multiple {q : ℝ} (hq : 0 < q) (a : ℝ) : Small (fun n => a*q^n) q := by
  intro t ht
  filter_upwards [geometric hq ht (a:=a) zero_lt_one] with n h
  simpa only [one_mul] using h.le

variable {f : ℕ → ℝ} {q : ℝ}

theorem back (h : Shape f) {p : ℝ} (hp : 0 < p) (n : ℕ)
    (cap : f (n+1) ≤ p * f n) : f n ≤ p^n := by
  have chain := PairedRate.half_chain f h.pos h.square hp cap
  have a := TurnBack.consecutive f p hp chain 0 n (Nat.zero_le _) (Nat.le_succ _)
  rw [Nat.sub_zero] at a
  exact a.trans (mul_le_of_le_one_left (pow_pos hp _).le h.base)

theorem sustain (h : Shape f) {p : ℝ} (hp : 0 < p) (n : ℕ)
    (high : p^n < f n) : p*f n < f (n+1) := by
  by_contra! last
  exact (not_le_of_gt high) (back h hp n last)

theorem exposed (h : Shape f) (hq : 0 < q) (fail : ¬ Caps f q) :
    ∃ s c : ℝ, q < s ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*s^n ≤ f n := by
  unfold Caps at fail
  push Not at fail
  obtain ⟨k,hk⟩ := fail
  have nz : 0 < f k := (mul_nonneg hq.le (h.pos _)).trans_lt (hk.trans_le (h.down (Nat.le_succ k)))
  obtain ⟨s,qs,fast⟩ := exists_between ((lt_div_iff₀ nz).mpr hk)
  have ps := hq.trans qs
  have first := (lt_div_iff₀ nz).mp fast
  have step (n : ℕ) (hn : k ≤ n) : s*f n ≤ f (n+1) := by
    by_contra! no
    exact (not_le_of_gt first) (PairedRate.half_chain f h.pos h.square ps no.le k hn)
  refine ⟨s,f k/s^k,qs,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  induction n,hn using Nat.le_induction with
  | base => exact (div_mul_cancel₀ _ (pow_pos ps _).ne').le
  | succ n hn ih =>
    rw [pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih ps.le).trans
      ((mul_comm _ _).le.trans (step n hn))

#print axioms vanishing_error
#print axioms geometric
#print axioms multiple
#print axioms back
#print axioms sustain
#print axioms exposed
end LastSignal

