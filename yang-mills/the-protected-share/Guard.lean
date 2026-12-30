import Forever
/-! n other reports. A fixed tested coordinate has two possible values. -/
noncomputable section
namespace EchoBox

def guardRow (z : Report) :=
  let u := z.1
  let v := z.2
  (weight (4*u,v)+weight (u,4*v))*(signal (4*u,v)-signal (u,4*v))^2

def guardMass (n : ℕ) := total guardRow (reports n) / 5^(n+1)

theorem guard_row_bounds (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    0 < guardRow (u,v) ∧ guardRow (u,v) ≤ 16 * (lostRow (4*u,v) + lostRow (u,4*v)) := by
  have d : 0 < signal (4*u,v) - signal (u,4*v) := by
    simp only [signal]
    field_simp
    nlinarith [mul_pos hu hv]
  change 0 < (weight (4*u,v)+weight (u,4*v))*(signal (4*u,v)-signal (u,4*v))^2 ∧
    (weight (4*u,v)+weight (u,4*v))*(signal (4*u,v)-signal (u,4*v))^2 ≤ _
  have l := flip_left (4*u) v (by positivity) hv
  have r := flip_right u (4*v) hu (by positivity)
  rw [show 4*u/4=u by ring] at l
  rw [show 4*v/4=v by ring,sub_sq_comm] at r
  refine ⟨mul_pos ?_ (sq_pos_of_pos d),?_⟩
  · simp only [weight]; positivity
  rw [add_mul,mul_add]
  exact add_le_add l r

private theorem guard_sum (n : ℕ) (xs : List Report) (h : ∀ z ∈ xs, Legal n z) :
    0 ≤ total guardRow xs ∧ total guardRow xs ≤ 16 * total lostRow (extendReports xs) ∧
    (xs ≠ [] → 0 < total guardRow xs) := by
  induction xs with
  | nil => simp [total,extendReports]
  | cons z xs ih =>
    obtain ⟨u,v⟩ := z
    obtain ⟨a,b,_⟩ := h (u,v) List.mem_cons_self
    obtain ⟨p,e⟩ := guard_row_bounds u v a b
    obtain ⟨q,k,_⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [total,extendReports]
    exact ⟨add_nonneg p.le q,by linarith only [e,k],fun _ => add_pos_of_pos_of_nonneg p q⟩

theorem guard_bounds (n : ℕ) :
    0 < guardMass n ∧ guardMass n ≤ 16 * (4/5:ℝ)^(n+1) := by
  obtain ⟨_,bd,pos⟩ := guard_sum n _ (state_invariant n)
  have nz : reports n ≠ [] := by
    intro h
    have t := (lost_bounds n).1
    simp [h,total] at t
  refine ⟨div_pos (pos nz) (by positivity),?_⟩
  rw [guardMass,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (bd.trans (mul_le_mul_of_nonneg_left (lost_bounds (n+1)).2 (by norm_num))) (by positivity)

def guardRatio (n t : ℕ) := (rate (n+1) ^ (2*t) * guardMass n) /
  (rate (n+1) ^ (2*t) * (36/25))

theorem guard_ratio_exact (n t : ℕ) : guardRatio n t = guardMass n / (36/25) := by
  have e := energy_live (n:=n+1) (by omega)
  have r : 0 < rate (n+1) := by unfold rate;positivity
  unfold guardRatio
  field_simp

theorem guard_ratio_positive (n t : ℕ) : 0 < guardRatio n t := by
  rw [guard_ratio_exact]
  exact div_pos (guard_bounds n).1 (by norm_num)

theorem guard_uniform (eps : ℝ) (he : 0 < eps) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t, 0 < guardRatio n t ∧ guardRatio n t < eps := by
  have lim := (tendsto_const_nhds (x:=(16:ℝ))).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num))
  rw [mul_zero] at lim
  obtain ⟨N,h⟩ := Filter.eventually_atTop.1 (lim.eventually (gt_mem_nhds he))
  refine ⟨N,fun n hn t => ⟨guard_ratio_positive _ _,?_⟩⟩
  rw [guard_ratio_exact,div_lt_iff₀ (by norm_num : (0:ℝ)<36/25)]
  have b : 16*(4/5:ℝ)^(n+1) < eps := h (n+1) (by omega)
  linarith only [he,b,(guard_bounds n).2]

#print axioms guard_row_bounds
#print axioms guard_bounds
#print axioms guard_ratio_exact
#print axioms guard_ratio_positive
#print axioms guard_uniform
end EchoBox
end
