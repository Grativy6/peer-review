import Grid

/- The three observations by themselves have types. The promise of a
complete square is what makes them a certificate of impossibility. -/
namespace CornerExample
open ArrowGrid

-- Free indices 0,1 denote x₁,x₂ and 2,3 denote y₁,y₂.
def given (M : Grid 2) : Prop :=
  M 0 0 = true ∧ M 0 1 = false ∧ M 1 0 = false

def three : List (Cell 2) := [(0,0),(0,1),(1,0)]

-- y₂ ∈ x₁ ∈ y₁ ∈ x₂
def floor : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | _ => 0

theorem path_ok (M : Grid 2) (h : given M) : (pack M three).Strat floor := by
  rcases h with ⟨a,b,c⟩
  simp [three,pack,atom,ArrowGrid.read,Direct.DB.Formula.Strat,a,b,c,floor]

theorem forced_gap (M : Grid 2) (h : given M) (t : ℕ → ℕ)
    (ht : (pack M three).Strat t) : t 1 = t 3 + 3 := by
  rcases h with ⟨a,b,c⟩
  simp [three,pack,atom,ArrowGrid.read,Direct.DB.Formula.Strat,a,b,c] at ht
  omega

theorem neither_direction (M : Grid 2) (h : given M) :
    ¬∃ t, (formula M).Strat t := by
  rw [direct_classification]
  rcases h with ⟨a,b,c⟩
  rintro (r|r)
  · have e : M 0 1 = M 0 0 := congrFun (congrFun r 0) 1
    simp [a,b] at e
  · have e : M 1 0 = M 0 0 := congrFun (congrFun r 1) 0
    simp [a,c] at e

-- The short edge also points upward. It skips two intervening levels.
def shortcut : Grid 2 := fun i j => decide (i = 0 ∧ j = 0)
theorem strict_is_weaker :
    (∀ i j, if shortcut i j then floor i.val < floor (2+j.val)
            else floor (2+j.val) < floor i.val) ∧
      (pack shortcut three).Strat floor ∧ ¬∃ t, (formula shortcut).Strat t :=
  ⟨by decide, path_ok _ (by simp [given, shortcut]), neither_direction _ (by simp [given, shortcut])⟩

end CornerExample

#print axioms CornerExample.path_ok
#print axioms CornerExample.forced_gap
#print axioms CornerExample.neither_direction
#print axioms CornerExample.strict_is_weaker
