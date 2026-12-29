import LagBound
/-!
Every norm of a fixed finite-difference filter can be measured
by finitely many scalar return readings. The residual estimate uses
the same time evolution at every lag in one space.
-/
open Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace ShortTime

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →L[ℂ] H) (v : H)

def filtered (n k : ℕ) : ℝ :=
  (inner ℂ v ((U^k) (((1-U)^n) v))).re

theorem recurrence (n k : ℕ) :
    filtered U v (n+1) k = filtered U v n k - filtered U v n (k+1) := by
  unfold filtered
  rw [pow_succ' (1-U),mul_apply_eq_comp,sub_apply,one_apply_eq_self,map_sub,inner_sub_right,
    Complex.sub_re,pow_succ U,mul_apply_eq_comp]

theorem symmetric_power (sym : ∀ x y, inner ℂ (U x) y = inner ℂ x (U y)) (n : ℕ)
    (x y : H) : inner ℂ ((U^n) x) y = inner ℂ x ((U^n) y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,sym,ih,← mul_apply_eq_comp,← pow_succ,pow_succ']

theorem weight (sym : ∀ x y, inner ℂ (U x) y = inner ℂ x (U y)) (n : ℕ) :
    filtered U v (n+n) 0 = ‖((1-U)^n) v‖^2 := by
  have s : ∀ x y, inner ℂ ((1-U) x) y = inner ℂ x ((1-U) y) := by
    intro x y
    simp only [sub_apply,one_apply_eq_self,inner_sub_left,inner_sub_right,sym]
  unfold filtered
  rw [pow_zero,one_apply_eq_self,pow_add,mul_apply_eq_comp,← symmetric_power _ s,
      norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

theorem filter_loss (f : Firm U) (n : ℕ) :
    ‖v‖ ≤ ‖((1-U)^n) v‖ + (n:ℝ) * ‖U v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((1-U)^n) v = ((1-U)^(n+1)) v + ((1-U)^n) (U v) := by
      rw [pow_succ,mul_apply_eq_comp,← map_add,sub_apply,one_apply_eq_self,sub_add_cancel]
    have s := (norm_add_le (((1-U)^(n+1)) v) (((1-U)^n) (U v))).trans
      (add_le_add_right (f.complement.power n (U v)) _)
    rw [← e] at s
    rw [Nat.cast_succ]
    linarith only [s,ih]

theorem exchange (W : H →L[ℂ] H) (comm : ∀ x, U (W x) = W (U x)) (n : ℕ) :
    ((1-U)^n) (v-W v) = ((1-U)^n) v - W (((1-U)^n) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,mul_apply_eq_comp]
    simp only [sub_apply,one_apply_eq_self,map_sub,comm]

variable {S : ℝ → H →L[ℂ] H}

theorem Law.split (p : Law S) (x : H) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖x-S t x‖ ≤ ‖((1-S 1)^n) x‖ + (n:ℝ)*‖S 1 x - S (1+t) x‖ := by
  have h : (0:ℝ) ≤ 1 := zero_le_one
  have comm (y : H) : S 1 (S t y) = S t (S 1 y) := by
    rw [← p.flow.add_apply _ h _ ht,add_comm,p.flow.add_apply _ ht _ h]
  have eq := filter_loss (S 1) (x-S t x) (p.firm h) n
  rw [exchange _ _ _ comm,map_sub,← p.flow.add_apply _ h _ ht] at eq
  exact eq.trans (add_le_add_left ((p.firm ht).complement.con (((1-S 1)^n) x)) _)

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] (A : ∀ i, V i →L[ℂ] V i)
    (z : ∀ i, V i)

theorem read_filter
    (data : ∀ k : ℕ, Tendsto (fun i => (inner ℂ (z i) (((A i)^k) (z i))).re)
      atTop (𝓝 ((inner ℂ v ((U^k) v)).re))) (n k : ℕ) :
    Tendsto (fun i => filtered (A i) (z i) n k) atTop (𝓝 (filtered U v n k)) := by
  induction n generalizing k with
  | zero => simpa [filtered] using data k
  | succ n ih =>
    simp_rw [recurrence]
    exact (ih k).sub (ih (k+1))

theorem norm_filter (sym : ∀ x y, inner ℂ (U x) y = inner ℂ x (U y))
    (sa : ∀ i x y, inner ℂ (A i x) y = inner ℂ x (A i y))
    (data : ∀ k : ℕ, Tendsto (fun i => (inner ℂ (z i) (((A i)^k) (z i))).re)
      atTop (𝓝 ((inner ℂ v ((U^k) v)).re))) (n : ℕ) :
    Tendsto (fun i => ‖((1-A i)^n) (z i)‖) atTop (𝓝 ‖((1-U)^n) v‖) := by
  have b := read_filter U v A z data (n+n) 0
  simp_rw [weight U v sym,fun i => weight (A i) (z i) (sa i)] at b
  simpa only [Real.sqrt_sq (norm_nonneg _)] using b.sqrt

#print axioms recurrence
#print axioms symmetric_power
#print axioms weight
#print axioms filter_loss
#print axioms exchange
#print axioms Law.split
#print axioms read_filter
#print axioms norm_filter
end ShortTime

