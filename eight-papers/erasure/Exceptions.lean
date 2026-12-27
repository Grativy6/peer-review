import EightEdges

/-! A second loss with BOTH edges 4 and 8 retained.
On a difference vector killed at ordinary nodes i and j, the low
polynomial is proportional to (t-i)(t-j). The two other readings
depend on that scalar and on d. Test their determinant modulo 11. -/
namespace EightEdges

def mixed (i j : K) (p : Source) := (low p i,low p j,fourth p,eighth p)
def flat : Source := hidden 0
def first : Source := ⟨2,1,8,1⟩
def second : Source := ⟨5,4,5,1⟩

theorem first_pair :
    mixed 1 3 first = mixed 1 3 flat ∧
    (low first 2,low first 5,low first 6,low first 7) = (3,9,10,5) := by decide

theorem second_pair :
    mixed 2 6 second = mixed 2 6 flat ∧
    (low second 1,low second 3,low second 5,low second 7) = (3,7,7,3) := by decide

def ordinary (i : Fin 9) : Prop :=
  0 < i.val ∧ i.val ≠ 4 ∧ i.val ≠ 8
instance (i : Fin 9) : Decidable (ordinary i) := by unfold ordinary;infer_instance

def determinantZero (i j : Fin 9) : Prop :=
  (4-(i.val:K))*(4-j.val)*8^3 = (8-(i.val:K))*(8-j.val)*4^3
instance (i j : Fin 9) : Decidable (determinantZero i j) := by unfold determinantZero;infer_instance

theorem only_two : ∀ i j : Fin 9, ordinary i → ordinary j → i < j →
    (determinantZero i j ↔ (i=1 ∧ j=3) ∨ (i=2 ∧ j=6)) := by
  decide +kernel

#print axioms first_pair
#print axioms second_pair
#print axioms only_two
end EightEdges
