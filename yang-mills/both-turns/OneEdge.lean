import TurningCost
open YM.Wilson
noncomputable section
namespace BothTurns
variable {N : ℕ} [NeZero N]
local notation "E" => TorusEdges N

def single (e : E) (t : ℝ) (f : E) := if f=e then t else 0

theorem single_energy (e : E) (t : ℝ) : energy (single e t) = t^2 := by
  rw [energy,Finset.sum_eq_single e]
  · simp [single]
  · intro j _ ne; simp [single,ne]
  · simp

omit [NeZero N] in
theorem one_corner (hN : 2 ≤ N) (e : E) (t : ℝ) (x : Torus3 N) (j l : Fin 3)
    (ne : j ≠ l) :
    let b := single e t
    (sides b x j l)^2 = (b (x,j))^2+(b (torusShift x j,l))^2+(b (torusShift x l,j))^2+(b (x,l))^2 := by
  rcases e with ⟨z,i⟩
  have f := torusShift_ne hN x j
  have g := torusShift_ne hN x l
  by_cases eq : z=x
  · subst z
    by_cases hj : j=i
    · subst i; simp [sides,single,f,g,ne.symm]
    · simp [sides,single,f,g,hj]
  · by_cases hj : j=i
    · subst i; simp [sides,single,Ne.symm eq,ne.symm]
    · simp [sides,single,Ne.symm eq,hj]

theorem pair_area (hN : 2 ≤ N) (e : E) (t : ℝ) (j l : Fin 3) (ne : j ≠ l) :
    let b := single e t
    (∑ x, (sides b x j l)^2) = 2*((∑ x, (b (x,j))^2) + ∑ x, (b (x,l))^2) := by
  intro b
  have rwc := fun x => one_corner hN e t x j l ne
  unfold b
  simp only [rwc,Finset.sum_add_distrib,shifted]
  ring

theorem single_faces (hN : 2 ≤ N) (e : E) (t : ℝ) : faces (single e t) = 4*t^2 := by
  have all (b : E → ℝ) : faces b =
      (∑ x, (sides b x 0 1)^2) + (∑ x, (sides b x 0 2)^2) + ∑ x, (sides b x 1 2)^2 := by
    simp [faces,Fin.sum_univ_three,Finset.sum_filter,Finset.sum_add_distrib,add_assoc]
  rw [all,pair_area hN e t 0 1 (by decide),pair_area hN e t 0 2 (by decide),
    pair_area hN e t 1 2 (by decide)]
  have k := single_energy e t
  rw [energy,Fintype.sum_prod_type] at k
  simp only [Fin.sum_univ_three,Finset.sum_add_distrib] at k
  linarith only [k]

#print axioms single_energy
#print axioms one_corner
#print axioms pair_area
#print axioms single_faces
end BothTurns
