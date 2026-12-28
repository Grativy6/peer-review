import Audit
import Boffa.NewFoundations

/- Recompile the very same conjunction in the other project's language.
Keep both banks of free names in an explicit context of length n+n. -/
namespace ArrowGrid
open Boffa.MembershipLanguage Boffa.NewFoundations
variable {n : ℕ}

def otherAtom (M : Grid n) (p : Cell n) : Formula (n+n) :=
  let x : Fin (n+n) := ⟨p.1.val,by omega⟩
  let y : Fin (n+n) := ⟨n+p.2.val,by omega⟩
  if read M p then .member x y else .member y x

def otherPack (M : Grid n) : List (Cell n) → Formula (n+n)
  | [] => .implies .falsum .falsum
  | p :: ps => .implies (.implies (otherAtom M p) (.implies (otherPack M ps) .falsum)) .falsum

def otherFormula (M : Grid n) :=
  otherPack M ((List.finRange n).product (List.finRange n))

theorem same_types (M : Grid n) (t : ℕ → ℕ) (ps : List (Cell n)) :
    (pack M ps).Strat t ↔ Stratifies id (otherPack M ps) (fun i => t i.val) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases e : read M p <;>
      simp [pack, Direct.DB.Formula.Strat, atom, otherAtom, otherPack, Stratifies, e, ih, eq_comm]

theorem same_truth {α : Type*} (R : α → α → Prop) (v : ℕ → α)
    (M : Grid n) (ps : List (Cell n)) :
    (pack M ps).holds R v ↔ Realize R (otherPack M ps) (fun i => v i.val) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases e : read M p <;>
      simp [pack, Direct.DB.Formula.holds, atom, otherAtom, otherPack, Realize, e, ih]

theorem compatible (M : Grid n) :
    (∃ t, (formula M).Strat t) ↔ Stratified (otherFormula M) := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,(same_types M t _).mp h⟩
  · rintro ⟨v,h⟩
    let t := fun i : ℕ => if hi : i < n+n then v ⟨i,hi⟩ else 0
    refine ⟨t,(same_types M _ _).mpr ?_⟩
    have e : (fun i : Fin (n+n) => t i.val) = v := by
      funext i
      simp [t,i.isLt]
    rw [e]
    exact h

theorem other_check (M : Grid n) : check M = true ↔ Stratified (otherFormula M) :=
  (check_spec M).trans (compatible M)

end ArrowGrid

#print axioms ArrowGrid.same_types
#print axioms ArrowGrid.same_truth
#print axioms ArrowGrid.compatible
#print axioms ArrowGrid.other_check
