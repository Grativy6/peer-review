import TwoAtATime
/-!
If a single label violates a proposed cap, the selected signal will
eventually violate every test of that cap with sufficiently small
additive slack. The winning label need not stabilize.
-/
open Filter
open scoped Topology
noncomputable section
namespace LastSignal

variable {f : ℕ → ℕ → ℝ} {ask keep : ℕ → ℕ} {q K : ℝ} {e : ℕ → ℝ}
    (h : ∀ i, Shape (f i)) (s : Screen f ask keep K e)

include h s in
theorem persists {r p A : ℝ} (hr : 0 < r) (more : r < p) (ha : 0 ≤ A)
    (enough : r ≤ (p-r)*A) {m : ℕ}
    (future : ∀ n ≥ m, e n ≤ r^n)
    (start : p^m + A*r^m < f (keep m) m) :
    ∀ n ≥ m, p^n + A*r^n < f (keep n) n := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact start
  | succ n hn ih =>
    have hp := hr.trans more
    have high := (le_add_of_nonneg_right (mul_nonneg ha (pow_pos hr n).le)).trans_lt ih
    have a := sustain (h (keep n)) hp n high
    have b := s.old n
    have c := future (n+1) (by omega)
    rw [pow_succ] at c
    rw [pow_succ,pow_succ]
    linarith only [a,b,c,mul_lt_mul_of_pos_left ih hp,
      mul_le_mul_of_nonneg_right enough (pow_pos hr n).le]

include h s in
theorem pressure (hq : 0 < q) (fine : Small e q)
    (bad : ¬ ∀ i, Caps (f i) q) :
    ∃ p : ℝ, q < p ∧ ∀ᶠ n in atTop, p^n < f (keep n) n := by
  push Not at bad
  obtain ⟨i,fail⟩ := bad
  obtain ⟨t,c,qt,hc,high⟩ := exposed (h i) hq fail
  obtain ⟨p,qp,pt⟩ := exists_between qt
  obtain ⟨r,qr,rp⟩ := exists_between qp
  have hr := hq.trans qr
  have hp := hq.trans qp
  have d := sub_pos.mpr rp
  let A := r/(p-r)
  have ha : 0 < A := div_pos hr d
  have ka : K > 0 := zero_lt_one.trans_le s.factor
  have bound := geometric hp pt (a:=K*(1+A)+1) hc
  obtain ⟨j,hj⟩ := eventually_atTop.1 ((fine r qr).and (high.and bound))
  obtain ⟨n,hn,yes⟩ := frequently_atTop.1 (s.fair i) j
  let m := n+1
  have jm : j ≤ m := by unfold m;omega
  obtain ⟨em,hm,bm⟩ := hj m jm
  have claim : p^m + A*r^m < f (keep m) m := by
    have t₀ := s.tryNew n
    rw [yes] at t₀
    change f i m ≤ K*f (keep m) m+e m at t₀
    have small := pow_le_pow_left₀ hr.le rp.le m
    apply lt_of_mul_lt_mul_left _ ka.le
    linarith only [t₀,em,hm,bm,small,mul_le_mul_of_nonneg_left small (mul_pos ka ha).le]
  have active := persists h s hr rp ha.le (mul_div_cancel₀ _ d.ne').symm.le
    (fun u hu => (hj u (jm.trans hu)).1) claim
  refine ⟨p,qp,?_⟩
  filter_upwards [eventually_ge_atTop m] with l hl
  exact (le_add_of_nonneg_right (mul_nonneg ha.le (pow_pos hr l).le)).trans_lt (active l hl)

def Pass (f : ℕ → ℕ → ℝ) (keep : ℕ → ℕ) (q : ℝ) (noise : ℕ → ℝ) (n : ℕ) :=
  f (keep n) (n+1) ≤ q * f (keep n) n + noise n

include h s in
theorem eventually_fails (hq : 0 < q) (fine : Small e q)
    (bad : ¬ ∀ i, Caps (f i) q) {noise : ℕ → ℝ} (small : Small noise q) :
    ∀ᶠ n in atTop, ¬ Pass f keep q noise n := by
  obtain ⟨p,qp,win⟩ := pressure h s hq fine bad
  obtain ⟨r,qr,rp⟩ := exists_between qp
  have b := geometric (hq.trans qr) rp (a:=1) (sub_pos.mpr qp)
  filter_upwards [win,b,small r qr] with n t u w
  have a := sustain (h _) (hq.trans qp) _ t
  unfold Pass
  linarith only [a,u,w,mul_lt_mul_of_pos_left t (sub_pos.mpr qp)]

include h s in
theorem replay_iff (hq : 0 < q) (fine : Small e q)
    {noise : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ noise n) (small : Small noise q) :
    (∀ i, Caps (f i) q) ↔ ∃ᶠ n in atTop, Pass f keep q noise n := by
  constructor
  · intro all
    exact (Eventually.of_forall (fun n =>
      (all (keep n) n).trans (le_add_of_nonneg_right (nonneg n)))).frequently
  · intro pass
    by_contra no
    exact pass (eventually_fails h s hq fine no small)

#print axioms persists
#print axioms pressure
#print axioms eventually_fails
#print axioms replay_iff
end LastSignal

