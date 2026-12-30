import Forever
noncomputable section
namespace EchoBox
/-! Separate witnesses for each history, including duplicate likelihood pairs.
The two posterior values include both possible directions of a single flip. -/
def offer (a : ℝ) (z : Report) (b : ℝ) : Prop :=
  ∃ f q y : ℝ, weight z/4 ≤ q ∧
    (y=m (z.1/4) (4*z.2) ∨ y=m (4*z.1) (z.2/4)) ∧
    b = 2*f*weight z*a*(signal z-y) - q*f^2

inductive Scan (a : ℝ) : List Report → ℝ → Prop
  | nil : Scan a [] 0
  | add {z zs b t} (h : offer a z b) (rest : Scan a zs t) : Scan a (z::zs) (b+t)

inductive Bill (n t : ℕ) : ℕ → ℝ → Prop
  | nil : Bill n t 0 0
  | add {k b s} (h : Scan ((rate n)^t) (reports n) b) (rest : Bill n t k s) :
      Bill n t (k+1) (b / 5^n + s)

theorem price_min (u v C : ℝ) (hu : 0 < u) (hv : 0 < v) (hc : 0 ≤ C)
    (z : ℝ) (hz : z = (u/4+4*v)/2 ∨ z = (4*u+v/4)/2) :
    (u+v)/2/4 ≤ ((u+v)/2+C*z)/(1+C) := by
  rw [le_div_iff₀ (by positivity : 0 < 1+C)]
  rcases hz with rfl|rfl <;> nlinarith [mul_nonneg hu.le hc,mul_nonneg hv.le hc]

theorem one_offer (n : ℕ) (z : Report) (a b : ℝ) (lz : Legal n z) (h : offer a z b) :
    b ≤ 4 * a^2 * worst z := by
  obtain ⟨f,q,y,price,flip,rfl⟩ := h
  have w : 0 ≤ weight z := div_nonneg (add_pos lz.1 lz.2.1).le (by norm_num)
  have claim : weight z * (signal z - y)^2 ≤ worst z := by
    rcases flip with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have sq := mul_nonneg w (sq_nonneg (f-4*a*(signal z-y)))
  linarith only [sq,mul_le_mul_of_nonneg_right price (sq_nonneg f),
    mul_le_mul_of_nonneg_left claim (sq_nonneg a)]

theorem scan_bound {n : ℕ} {a b : ℝ} {xs : List Report} (hs : Scan a xs b)
    (h : ∀ z ∈ xs, Legal n z) : b ≤ 4*a^2*total worst xs := by
  induction hs with
  | nil => simp [total]
  | @add z zs b t hx _ ih =>
    rw [total,mul_add]
    exact add_le_add (one_offer n z a b (h z List.mem_cons_self) hx)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem bill_bound {n t k : ℕ} {x : ℝ} (h : Bill n t k x) :
    x ≤ k * (4 * (rate n ^ t)^2 * total worst (reports n) / 5^n) := by
  induction h with
  | nil => simp
  | @add k b s hx _ ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add (div_le_div_of_nonneg_right (scan_bound hx (state_invariant n)) (by positivity)) ih

theorem silent {n t : ℕ} {x : ℝ} (hn : 0 < n) (h : Bill n t n x) :
    x / ((rate n ^ t)^2*energy n) ≤ allowance n t := by
  have ep := energy_live hn
  have rp : 0 < rate n := by unfold rate; positivity
  unfold allowance relative budget
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (bill_bound h).trans_eq (by ring)

theorem any_reader (eps : ℝ) (he : 0 < eps) :
    ∃ N : ℕ, ∀ n ≥ N, 1-eps < rate n ∧ rate n < 1 ∧
      ∀ (t : ℕ) (x : ℝ), Bill n t n x → x / ((rate n ^ t)^2*energy n) < eps := by
  obtain ⟨N,h⟩ := forever eps he
  refine ⟨N+1,fun n hn => ?_⟩
  obtain ⟨u,v,w⟩ := h n (by omega)
  exact ⟨u,v,fun t x q => (silent (by omega) q).trans_lt (w t)⟩

#print axioms price_min
#print axioms one_offer
#print axioms scan_bound
#print axioms bill_bound
#print axioms silent
#print axioms any_reader
end EchoBox
end
