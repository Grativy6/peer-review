import GuardAnchor
import Readers
/-! A stack of readers with separate weights at every report history.
The correlation is signed. A protected reader has correlation equal to its mass. -/
noncomputable section
namespace EchoBox
inductive Row (a : ℝ) : List Report → ℝ → ℝ → Prop
  | nil : Row a [] 0 0
  | next {z : Report} {zs s c} (f y : ℝ)
      (flip : y=m (z.1/4) (4*z.2) ∨ y=m (4*z.1) (z.2/4))
      (rest : Row a zs s c) :
      Row a (z::zs) (weight z*f^2+s) (f*weight z*a*(signal z-y)+c)

theorem scan_certificate {a s c : ℝ} {xs : List Report} {l : ℕ} (r : Row a xs s c)
    (ok : ∀ z ∈ xs, Legal l z) (k : ℝ) : Scan a xs (2*k*c-k^2*s) := by
  induction r with
  | nil => rw [mul_zero,mul_zero,sub_zero]; exact .nil
  | @next z zs s c f y flip rest ih =>
    obtain ⟨u,v,_⟩ := ok z List.mem_cons_self
    have w : 0 ≤ weight z := div_nonneg (add_pos u v).le (by norm_num)
    have hx : offer a z (2*(k*f)*weight z*a*(signal z-y)-weight z*(k*f)^2) :=
      ⟨k*f,weight z,y,by linarith,flip,rfl⟩
    have h := Scan.add hx (ih (fun x h => ok x (List.mem_cons_of_mem _ h)))
    convert h using 1
    ring

inductive Choir (n t : ℕ) (η : ℝ) : ℕ → ℝ → Prop
  | nil : Choir n t η 0 0
  | add {k s c r} (row : Row (rate n ^ t) (reports n) s c)
      (clear : η*s ≤ |c|) (rest : Choir n t η k r) :
      Choir n t η (k+1) (s/5^n + r)

theorem bill_certificate {n t k : ℕ} {η r : ℝ} (h : Choir n t η k r) (pos : 0 < η) :
    ∃ x, Bill n t k x ∧ η^2*r ≤ x := by
  induction h with
  | nil => exact ⟨0,.nil,by simp⟩
  | @add k s c r row clear rest ih =>
    obtain ⟨x,bill,le⟩ := ih
    have h (z : ℝ) (hz : η^2*s ≤ 2*z*c-z^2*s) :
        ∃ y, Bill n t (k+1) y ∧ η^2*(s/5^n+r) ≤ y := by
      refine ⟨_,.add (scan_certificate row (state_invariant n) z) bill,?_⟩
      rw [mul_add,← mul_div_assoc]
      exact add_le_add (div_le_div_of_nonneg_right hz (by positivity)) le
    rcases le_total 0 c with hc|hc
    · rw [abs_of_nonneg hc] at clear
      exact h η (by linarith only [mul_le_mul_of_nonneg_left clear pos.le])
    rw [abs_of_nonpos hc] at clear
    exact h (-η) (by linarith only [mul_le_mul_of_nonneg_left clear pos.le])

theorem anchor_dominates (n t : ℕ) : (rate (n+1)^t)^2 * energy (n+1) ≤ anchor n t := by
  rw [anchor_exact,mul_comm 2 t,pow_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [(energy_bounds (n+1)).2]

theorem whole_choir {η ε : ℝ} (hp : 0 < η) (ep : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ, ∀ r S : ℝ, anchor n t ≤ S →
      Choir (n+1) t η (n+1) r → r/S < ε := by
  obtain ⟨N,h⟩ := any_reader (η^2*ε) (by positivity)
  refine ⟨N,fun n hn t r S big bill => ?_⟩
  obtain ⟨x,bx,good⟩ := bill_certificate bill hp
  have a := (h (n+1) (by omega)).2.2 t x bx
  have e := energy_live (n:=n+1) (by omega)
  have p : 0 < rate (n+1) := by unfold rate;positivity
  rw [div_lt_iff₀ (by positivity)] at a
  rw [div_lt_iff₀ ((anchor_pos n t).trans_le big)]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg η)
  rw [← mul_assoc]
  exact (good.trans_lt a).trans_le (mul_le_mul_of_nonneg_left ((anchor_dominates n t).trans big)
    (by positivity))

#print axioms scan_certificate
#print axioms bill_certificate
#print axioms anchor_dominates
#print axioms whole_choir
end EchoBox
end
