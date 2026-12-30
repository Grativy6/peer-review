import NoSharedSquare
/-! Four sparse classes cover all spatial links of an even torus.
Coordinates below are reduced modulo two by a ring homomorphism,
so a step across the periodic seam has the same effect. -/
open YM.Wilson
noncomputable section
namespace AllAtOnce

abbrev Color := ZMod 2 × ZMod 2

def label (x : Torus3 2) (i : Fin 3) : Color :=
  ![(x 1,x 1+x 2),(x 0+x 2,1+x 0),(1+x 1,x 0)] i

def different (a b c d : Color) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

theorem pattern (x : Torus3 2) (i j : Fin 3) (lt : i < j) :
    different (label x i) (label (torusShift x i) j)
      (label (torusShift x j) i) (label x j) := by
  have f (a b c : ZMod 2) : ∀ i j : Fin 3, i < j →
      let u : Torus3 2 := ![a,b,c]
      different (label u i) (label (torusShift u i) j)
        (label (torusShift u j) i) (label u j) := by
    revert a b c
    unfold different
    decide
  have h : (![x 0,x 1,x 2] : Torus3 2) = x := by funext k; fin_cases k <;> rfl
  have t := f (x 0) (x 1) (x 2) i j lt
  dsimp only at t
  rwa [h] at t

variable {N : ℕ} [NeZero N] (even : 2 ∣ N)
def parity (x : Torus3 N) : Torus3 2 := fun j => ZMod.castHom even (ZMod 2) (x j)
def color (e : TorusEdges N) := label (parity even e.1) e.2

omit [NeZero N] in
theorem seam (x : Torus3 N) (i : Fin 3) :
    parity even (torusShift x i) = torusShift (parity even x) i := by
  funext j
  simp only [parity,torusShift,Pi.add_apply,map_add]
  by_cases h : j=i
  · simp only [h,ite_true,map_one]
  · simp only [ite_eq_right h,map_zero]

omit [NeZero N] in
theorem four (a : Color) : SparseColumns {e : TorusEdges N | color even e = a} := by
  intro p u hu v hv
  rcases p with ⟨x,⟨⟨i,j⟩,lt⟩⟩
  have same : color even u = color even v := hu.1.trans hv.1.symm
  have pat := pattern (parity even x) i j lt
  rw [← seam,← seam] at pat
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := pat
  have hu' := hu.2
  have hv' := hv.2
  simp only [faceLinks,Set.mem_insert_iff,Set.mem_singleton_iff] at hu' hv'
  rcases hu' with rfl|rfl|rfl|rfl <;> rcases hv' with rfl|rfl|rfl|rfl <;>
    first | rfl | (unfold color at same; dsimp only at same; tauto)

theorem count : Fintype.card Color = 4 := by
  rw [Fintype.card_prod,ZMod.card]

#print axioms pattern
#print axioms seam
#print axioms four
#print axioms count
end AllAtOnce
