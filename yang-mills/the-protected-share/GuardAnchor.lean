import Guard

namespace EchoBox
noncomputable section

def branch (a b : ℝ) (z : Report) : Report := (a*z.1,b*z.2)
def projected (n : ℕ) (a b : ℝ) :=
  total (fun z => signedRow (branch a b z)) (reports n) /
  total (fun z => weight (branch a b z)) (reports n)

private theorem conditional_totals (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) (xs : List Report) (h : ∀ z ∈ xs, Legal n z) :
    total (fun z => signedRow (branch a b z)) xs =
      (a * total Prod.fst xs - b * total Prod.snd xs)/2 ∧
    total (fun z => weight (branch a b z)) xs =
      (a * total Prod.fst xs + b * total Prod.snd xs)/2 := by
  induction xs with
  | nil => simp [total]
  | cons z xs ih =>
    obtain ⟨p,q⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨u,v,_⟩ := h z List.mem_cons_self
    have one : signedRow (branch a b z) = (a*z.1-b*z.2)/2 := by
      unfold signedRow weight signal branch
      dsimp
      field_simp
    have two : weight (branch a b z) = (a*z.1+b*z.2)/2 := rfl
    simp only [total,one,two,p,q]
    constructor <;> ring

theorem projected_value (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    projected n a b = (a-b)/(a+b) := by
  obtain ⟨p,q⟩ := conditional_totals a b ha hb n _ (state_invariant n)
  rw [projected,p,q,(column_masses n).1,(column_masses n).2.1]
  field_simp

def anchor (n t : ℕ) :=
  (rate (n+1)^t * (projected n 4 1 - projected n 1 4))^2

theorem anchor_exact (n t : ℕ) :
    anchor n t = rate (n+1)^(2*t) * (36/25) := by
  rw [anchor,projected_value n 4 1 (by norm_num) (by norm_num),
    projected_value n 1 4 (by norm_num) (by norm_num),mul_pow,mul_comm 2 t,pow_mul]
  ring

theorem anchor_pos (n t : ℕ) : 0 < anchor n t := by
  have h := energy_live (n:=n+1) (by omega)
  have r : 0 < rate (n+1) := by unfold rate;positivity
  rw [anchor_exact]
  positivity

def protectedMass (n t : ℕ) := rate (n+1)^(2*t)*guardMass n

theorem fraction_exact (n t : ℕ) : protectedMass n t / anchor n t = guardRatio n t := by
  rw [anchor_exact]; rfl

theorem pool_small (eps : ℝ) (he : 0 < eps) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ, ∀ S : ℝ, anchor n t ≤ S →
      0 < protectedMass n t / S ∧ protectedMass n t / S < eps := by
  obtain ⟨N,h⟩ := guard_uniform eps he
  refine ⟨N,fun n hn t S b => ?_⟩
  have pos := anchor_pos n t
  obtain ⟨u,v⟩ := h n hn t
  rw [← fraction_exact,lt_div_iff₀ pos,zero_mul] at u
  rw [← fraction_exact] at v
  exact ⟨div_pos u (pos.trans_le b),(div_le_div_of_nonneg_left u.le pos b).trans_lt v⟩

#print axioms projected_value
#print axioms anchor_exact
#print axioms anchor_pos
#print axioms fraction_exact
#print axioms pool_small
end
end EchoBox
