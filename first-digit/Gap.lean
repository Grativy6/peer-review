import Finish

/-! How much can a midpoint printer lose against the best possible
choice for the same fixed window? At most two signs. Four signs suffice
to exhibit the full loss. -/
noncomputable section
namespace Tail

def Keeps (l r : ℝ) (w : ℕ → Bool) (k : ℕ) :=
  ∀ x : ℝ, l ≤ x → x ≤ r → Finishes w k x

def toward (l r : ℝ) := write (fun _ => (l+r)/2)

theorem within_two {l r : ℝ} (hl : -2 ≤ l) (h : l ≤ r) (hr : r ≤ 2)
    {w : ℕ → Bool} {k : ℕ} (opt : Keeps l r w (k+2)) : Keeps l r (toward l r) k := by
  have a := (abs_le.mp ((finish_iff _ _ _).mp (opt _ le_rfl h))).1
  have b := (abs_le.mp ((finish_iff _ _ _).mp (opt _ h le_rfl))).2
  have width : r-l ≤ 2*scale k := by
    linarith [scale_step k,scale_step (k+1),scale_pos k]
  intro x hx hx'
  rw [finish_iff]
  apply prefix_bound _ x (by rw [abs_le];constructor <;> linarith)
  intro i hi
  have s : scale k ≤ scale (i+1) := scale_down hi
  rw [abs_le]
  constructor <;> linarith

def smallTape (i : ℕ) := decide (0 < i)

theorem four_signs : Keeps (-10/81) (54/81) smallTape 4 := by
  have pos : center smallTape 4 = 22/81 := by
    norm_num [center,Finset.sum_range_succ,delta,scale,smallTape]
  intro x a b
  rw [finish_iff,pos,abs_le]
  norm_num [scale]
  constructor <;> linarith

theorem third_fails : ¬ Keeps (-10/81) (54/81) (toward (-10/81) (54/81)) 3 := by
  intro g
  have bad := (finish_iff _ _ _).mp (g _ le_rfl (by norm_num))
  have pos : center (toward (-10/81) (54/81)) 3 = 42/81 := by
    unfold toward
    rw [writes]
    norm_num [walk,delta,scale]
  rw [pos] at bad
  norm_num [scale] at bad

theorem exact_gap :
    Keeps (-10/81) (54/81) (toward (-10/81) (54/81)) 2 ∧
    ¬ Keeps (-10/81) (54/81) (toward (-10/81) (54/81)) 3 ∧
    Keeps (-10/81) (54/81) smallTape 4 ∧
    ∀ w, ¬ Keeps (-10/81) (54/81) w 5 := by
  refine ⟨within_two (by norm_num) (by norm_num) (by norm_num) four_signs,
    third_fails,four_signs,?_⟩
  exact fun _ best => third_fails (within_two (by norm_num) (by norm_num) (by norm_num) best)

#print axioms within_two
#print axioms four_signs
#print axioms third_fails
#print axioms exact_gap
end Tail
