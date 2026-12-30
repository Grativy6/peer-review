import Shift
noncomputable section
namespace EchoBox

def plus (n : ℕ) (f : Report → ℝ) := total (fun z => z.1 * f z) (reports n) / 5^n
def minus (n : ℕ) (f : Report → ℝ) := total (fun z => z.2 * f z) (reports n) / 5^n
def transition (n : ℕ) (f : Report → ℝ) (z : Report) :=
  let p := z.1 / (z.1+z.2)
  (f z + (p*plus n f + (1-p)*minus n f))/2
def rate (n : ℕ) := (1+energy n)/2

def worst (z : Report) :=
  max (weight z * (signal z - m (z.1/4) (4*z.2))^2)
      (weight z * (signal z - m (4*z.1) (z.2/4))^2)
def budget (n : ℕ) := n * (total worst (reports n) / 5^n)
def relative (n t : ℕ) :=
  ((rate n ^ t)^2 * budget n) / ((rate n ^ t)^2 * energy n)

private theorem sums (n : ℕ) (xs : List Report) (h : ∀ z ∈ xs, Legal n z) :
    total (fun z => z.1*signal z) xs = total signedRow xs + total squareRow xs ∧
    total (fun z => z.2*signal z) xs = total signedRow xs - total squareRow xs ∧
    total worst xs ≤ 16*total lostRow xs := by
  induction xs with
  | nil => simp [total]
  | cons z xs ih =>
    obtain ⟨a,b,c⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨u,v,zp⟩ := h z (List.mem_cons_self)
    have w : worst z ≤ 16*lostRow z :=
      max_le (flip_left z.1 z.2 u v) (flip_right z.1 z.2 u v)
    have e : weight z * signal z = (z.1-z.2)/2 :=
      (row_account n z ⟨u,v,zp⟩).1
    have plusId : z.1*signal z = signedRow z + squareRow z := by
      unfold signedRow squareRow
      clear e
      unfold weight signal
      field_simp
      ring
    have minusId : z.2*signal z = signedRow z - squareRow z := by
      unfold signedRow squareRow
      unfold weight signal
      field_simp
      ring
    simp only [total]
    exact ⟨by linarith only [a,plusId],by linarith only [b,minusId],by linarith only [c,w]⟩

theorem averages (n : ℕ) : plus n signal = energy n ∧ minus n signal = -energy n := by
  obtain ⟨a,b,_⟩ := sums n _ (state_invariant n)
  have z := mean_zero n
  unfold mean at z
  unfold plus minus energy
  rw [a,b,add_div,sub_div,z,zero_add,zero_sub]
  exact ⟨rfl,rfl⟩

theorem eigen (n : ℕ) (z : Report) (hz : z ∈ reports n) :
    transition n signal z = rate n * signal z := by
  obtain ⟨a,b⟩ := averages n
  obtain ⟨u,v,_⟩ := state_invariant n z hz
  unfold transition rate
  simp only [a,b,signal]
  field_simp
  ring

private theorem scaled_sum (a : ℝ) (f : Report → ℝ) (xs : List Report) :
    total (fun z => f z * (a*signal z)) xs = a * total (fun z => f z * signal z) xs := by
  induction xs with
  | nil => simp [total]
  | cons z xs ih => simp only [total,ih];ring

theorem eigen_scaled (n : ℕ) (z : Report) (hz : z ∈ reports n) (a : ℝ) :
    transition n (fun y => a*signal y) z = a * (rate n * signal z) := by
  rw [← eigen n z hz]
  unfold transition plus minus
  rw [scaled_sum a Prod.fst,scaled_sum a Prod.snd]
  ring

theorem budget_upper (n : ℕ) : budget n ≤ 16*n*(4/5:ℝ)^n := by
  have t := (sums n _ (state_invariant n)).2.2.trans
    (mul_le_mul_of_nonneg_left (lost_bounds n).2 (by norm_num))
  unfold budget
  rw [div_pow]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right t
    (by positivity : (0:ℝ) ≤ 5^n)) (Nat.cast_nonneg n)).trans_eq (by ring)

theorem energy_live {n : ℕ} (hn : 0 < n) : 0 < energy n := by
  have t := pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num) hn.ne'
  linarith only [t,(energy_strict n).1]

theorem same_delay {n : ℕ} (hn : 0 < n) (t : ℕ) :
    relative n t = budget n / energy n := by
  have h := energy_live hn
  exact ratio_after_delay _ _ _ t (by unfold rate; positivity) h

#print axioms averages
#print axioms eigen
#print axioms eigen_scaled
#print axioms budget_upper
#print axioms energy_live
#print axioms same_delay
end EchoBox
end
