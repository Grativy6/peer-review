import Std

/-! Small independent checks of the arithmetic and the sign obstruction.
    These statements need only Lean's standard library. -/
namespace OffWithWhichRow

def minor2 (a b c d : Int) := a*d - b*c

def minor3 (a b c d e f g h i : Int) :=
  a * minor2 e f h i - b * minor2 d f g i + c * minor2 d e g h

/-- The discarded top row on p. 152. -/
theorem printing152 :
    (minor2 5 (-5) (-3) (-3), minor2 (-5) (-3) (-3) (-3),
      minor2 (-3) (-1) (-3) 3) = (-30,6,-12) ∧
    (minor3 2 (-1) 2 1 2 1 1 (-1) (-2),
     minor3 (-1) 2 1 2 1 (-1) (-1) (-2) (-1),
     minor3 2 1 (-3) 1 (-1) 2 (-2) (-1) (-1)) = (-15,6,12) := by decide

/-- The sign of the new bottom entry in the prose on p. 155. -/
theorem printing155 :
    minor2 (-1) (-2) 2 6 = -2 ∧ minor2 6 0 8 (-2) = -12 ∧
    minor2 6 0 8 2 = 12 := by decide

def sign (x : Bool) : Int := if x then 1 else -1

def obstructed (a b c d e f g h i : Int) : Prop :=
  minor2 a b d e = 0 ∨ minor2 b c e f = 0 ∨
  minor2 d e g h = 0 ∨ minor2 e f h i = 0 ∨
  minor3 a b c d e f g h i = 0

set_option maxRecDepth 8192 in
/-- Any nine signs in a 3-by-3 square trigger a zero at one of two scales. -/
theorem two_scales : ∀ a b c d e f g h i : Bool,
    obstructed (sign a) (sign b) (sign c) (sign d) (sign e)
      (sign f) (sign g) (sign h) (sign i) := by
  unfold obstructed
  decide +kernel

def block2 (m : Nat → Nat → Int) (i j : Nat) : Int :=
  minor2 (m i j) (m i (j+1)) (m (i+1) j) (m (i+1) (j+1))

def block3 (m : Nat → Nat → Int) (i j : Nat) : Int :=
  minor3 (m i j) (m i (j+1)) (m i (j+2))
    (m (i+1) j) (m (i+1) (j+1)) (m (i+1) (j+2))
    (m (i+2) j) (m (i+2) (j+1)) (m (i+2) (j+2))

/-- Two necessary parts of the interior-divisor test on an n-by-n square. -/
def openAtTwoScales (m : Nat → Nat → Int) (n : Nat) : Prop :=
  (∀ i j, 0 < i → 0 < j → i+2 < n → j+2 < n → block2 m i j ≠ 0) ∧
  (∀ i j, 0 < i → 0 < j → i+3 < n → j+3 < n → block3 m i j ≠ 0)

/-- Extend any row and column permutations arbitrarily outside 0,...,n-1.
    In fact no reindexing at all can clear these two scales. -/
theorem no_sign_order {n : Nat} (hn : 5 ≤ n)
    (m : Nat → Nat → Bool) (rows cols : Nat → Nat) :
    ¬ openAtTwoScales (fun i j => sign (m (rows i) (cols j))) n := by
  rintro ⟨pairs, triples⟩
  let s := fun i j => m (rows i) (cols j)
  have h := two_scales (s 1 1) (s 1 2) (s 1 3) (s 2 1) (s 2 2)
    (s 2 3) (s 3 1) (s 3 2) (s 3 3)
  rcases h with h | h | h | h | h
  · exact pairs 1 1 (by decide) (by decide) (by omega) (by omega) h
  · exact pairs 1 2 (by decide) (by decide) (by omega) (by omega) h
  · exact pairs 2 1 (by decide) (by decide) (by omega) (by omega) h
  · exact pairs 2 2 (by decide) (by decide) (by omega) (by omega) h
  · exact triples 1 1 (by decide) (by decide) (by omega) (by omega) h

#print axioms no_sign_order
#print axioms printing152
#print axioms printing155
#print axioms two_scales
end OffWithWhichRow

