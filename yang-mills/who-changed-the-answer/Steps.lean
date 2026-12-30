import Readers
noncomputable section
namespace EchoBox

def run (n : ℕ) : ℕ → Report → ℝ
  | 0 => signal
  | k+1 => transition n (run n k)

private theorem same_total (f g : Report → ℝ) (xs : List Report) (h : ∀ z ∈ xs, f z = g z) :
    total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rw [total,total,h z List.mem_cons_self,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem after_steps (n t : ℕ) : ∀ z ∈ reports n, run n t z = rate n ^ t * signal z := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    intro z hz
    rw [run,pow_succ, mul_assoc,← eigen_scaled n z hz]
    have eq (f : Report → ℝ) :
        total (fun y => f y * run n t y) (reports n) =
          total (fun y => f y * (rate n ^ t * signal y)) (reports n) :=
      same_total _ _ _ (fun y hy => by rw [ih y hy])
    unfold transition plus minus
    rw [ih z hz,eq Prod.fst,eq Prod.snd]

theorem actual_energy (n t : ℕ) :
    total (fun z => weight z * (run n t z)^2) (reports n) / 5^n =
      (rate n ^ t)^2 * energy n := by
  have eq (xs : List Report) (h : ∀ z ∈ xs, z ∈ reports n) :
      total (fun z => weight z * (run n t z)^2) xs = (rate n^t)^2 * total squareRow xs := by
    induction xs with
    | nil => simp [total]
    | cons z xs ih =>
      rw [total,total,after_steps n t z (h z List.mem_cons_self),ih
        (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      unfold squareRow
      ring
  rw [eq _ (fun _ h => h),energy,mul_div_assoc]

theorem real_window (eps : ℝ) (he : 0 < eps) :
    ∃ N : ℕ, ∀ n ≥ N, 1-eps < rate n ∧ rate n < 1 ∧
      ∀ (t : ℕ) (x : ℝ), Bill n t n x →
      x / (total (fun z => weight z * (run n t z)^2) (reports n) / 5^n) < eps := by
  simp_rw [actual_energy]
  exact any_reader eps he

#print axioms after_steps
#print axioms actual_energy
#print axioms real_window
end EchoBox
end
