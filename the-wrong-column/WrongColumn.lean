import Std

/-! A diagnostic based on the signed recurrence in Lovelace's Note G (1843),
equation (8), through B₉. Our storage rule and substituted read are experimental.
A tick is 1/s. Only the completed outputs are stored on this grid. -/

namespace NoteG

/-- Store either adjacent integer to a/d. At a grid point both choices coincide. -/
def adjacent (a d t : Int) : Prop := -d < d*t - a ∧ d*t - a < d

/-- The outputs are a,b,c,d in V21 through V24 and two continuations at B₉.
The correct continuation x reads d. The experimental fault y reads b again. -/
def run (s a b c d x y : Int) : Prop :=
  adjacent s 6 a ∧
  adjacent (3*s - 20*a) 10 b ∧
  adjacent (5*s - 42*a - 70*b) 14 c ∧
  adjacent (7*s - 72*a - 252*b - 168*c) 18 d ∧
  adjacent (9*s - 110*a - 660*b - 924*c - 330*d) 22 x ∧
  adjacent (9*s - 110*a - 660*b - 924*c - 330*b) 22 y

def err (s t : Int) := 66*t - 5*s

/-- Signs and a separating margin. No assumption that rounding is deterministic. -/
theorem margin {s a b c d x y k : Int} (grid : s = 30*k + 10) (h : run s a b c d x y) :
    (err s y < 0 ∧ 386 ≤ err s x + err s y) ∨
    (0 < err s y ∧ err s x + err s y ≤ -386) := by
  unfold run adjacent at h
  unfold err
  have ha : a = 5*k + 1 ∨ a = 5*k + 2 := by omega
  rcases ha with ha | ha
  · right
    omega
  · left
    have hb : b = -k - 1 := by omega
    let q := 7*c - 5*(15*k+5) + 21*a + 35*b
    let r := 9*d - 7*(15*k+5) + 36*a + 126*b + 84*c
    have hq : -6 ≤ q := by omega
    have hr : r ≤ 8 := by omega
    have hrq : r - 3*q = 9*(d - 4*k - 4 + 7*c) + 1 := by omega
    have cut : d - 4*k - 4 + 7*c ≤ 2 := by omega
    have cap : r - 3*q ≤ 19 := by omega
    omega

/-- Error in sixty-sixths of a tick, since the exact target is 5/66. -/
def distance (s t : Int) : Int := if err s t < 0 then -err s t else err s t

theorem decimal_grid (p : Nat) : ∃ k : Int, (10:Int)^(p+1) = 30*k + 10 := by
  induction p with
  | zero => exact ⟨0, by decide⟩
  | succ p ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨10*k + 3, ?_⟩
    rw [Int.pow_succ, hk]
    omega

/-- At any positive number of decimal places, the fault is strictly closer.
This also rules out a tie between the outputs. -/
theorem wrong_column_wins (p : Nat) {a b c d x y : Int}
    (h : run ((10:Int)^(p+1)) a b c d x y) :
    distance ((10:Int)^(p+1)) y + 386 ≤ distance ((10:Int)^(p+1)) x := by
  obtain ⟨_, hk⟩ := decimal_grid p
  have z := margin hk h
  unfold distance
  split <;> split <;> omega

/-- Witnesses sharpness at six decimal places with adjacent (mixed) choices. -/
theorem sharp :
    run (10^6) 166667 (-33334) 23811 (-33339) 75798 75723 ∧
    distance (10^6) 75723 + 386 = distance (10^6) 75798 := by
  unfold run adjacent
  decide

/-- Scale 210 is a useful negative control. Both reads are then identical. -/
theorem other_grid : run 210 35 (-7) 5 (-7) 16 16 := by
  unfold run adjacent
  decide

/-- Store the nearest tick, breaking a tie toward positive infinity. -/
def store (a d : Int) := (2*a + d) / (2*d)

def first (s : Int) := store s 6
def second (s : Int) := store (3*s - 20*first s) 10
def third (s : Int) := store (5*s - 42*first s - 70*second s) 14
def fourth (s : Int) :=
  store (7*s - 72*first s - 252*second s - 168*third s) 18
def last (s z : Int) :=
  store (9*s - 110*first s - 660*second s - 924*third s - 330*z) 22

theorem nearest_run (s : Int) :
    run s (first s) (second s) (third s) (fourth s) (last s (fourth s)) (last s (second s)) := by
  unfold run adjacent
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold first store
    omega
  · unfold second store
    omega
  · unfold third store
    omega
  · unfold fourth store
    omega
  · unfold last store
    omega
  · unfold last store
    omega

/-- V22 minus V24, then both signed errors, in the order intended, substituted. -/
def reading (s : Int) : Int × Int × Int :=
  (second s - fourth s, err s (last s (fourth s)), err s (last s (second s)))

theorem shift (s t : Int) : reading (s + 2310*t) = reading s := by
  have h1 : first (s + 2310*t) = first s + 385*t := by
    unfold first store
    omega
  have h2 : second (s + 2310*t) = second s - 77*t := by
    unfold second
    rw [h1]
    unfold store
    omega
  have h3 : third (s + 2310*t) = third s + 55*t := by
    unfold third
    rw [h1, h2]
    unfold store
    omega
  have h4 : fourth (s + 2310*t) = fourth s - 77*t := by
    unfold fourth
    rw [h1,h2,h3]
    unfold store
    omega
  have h5 (z : Int) : last (s + 2310*t) (z - 77*t) = last s z + 175*t := by
    unfold last
    rw [h1,h2,h3]
    unfold store
    omega
  unfold reading
  rw [h4,h2,h5,h5]
  unfold err
  exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

theorem six_places (p : Nat) :
    reading (10^(p+1+6)) = reading (10^(p+1)) := by
  have h : (10:Int)^(p+1+6) = 10^(p+1) + 2310*(4329*10^p) := by
    rw [Int.pow_add, Int.pow_succ]
    change (10:Int)^p * 10 * 1000000 = _
    omega
  rw [h,shift]

theorem first_six :
    reading (10^1) = (17, 11038, -5792) ∧ reading (10^2) = (16, 10456, -5384) ∧
    reading (10^3) = (12, 7672, -4208) ∧ reading (10^4) = (9, 5506, -3404) ∧
    reading (10^5) = (10, 6088, -3812) ∧ reading (10^6) = (14, 8872, -4988) := by decide

theorem four_places :
    run 10000 1667 (-334) 240 (-343) 841 706 ∧
    last 10000 (fourth 10000) = 841 ∧ last 10000 (second 10000) = 706 := by
  unfold run adjacent
  decide

/-- Exact control. These are signed rational values, not rounded ticks. -/
def b₁ : Rat := 1/6
def b₃ : Rat := 3/10 - 2*b₁
def b₅ : Rat := 5/14 - 3*b₁ - 5*b₃
def b₇ (a : Rat) : Rat := 7/18 - 4*b₁ - 14*b₃ - a*b₅
def b₉ (z : Rat) : Rat := 9/22 - 5*b₁ - 30*b₃ - 42*b₅ - 15*z

/-- Change only the V24 cell by a single grid tick in the shared prefix.
Even allowing new rounding choices, the two response intervals are disjoint. -/
theorem tap {s a b c d x y x' y' : Int} (h : run s a b c d x y)
    (hx : adjacent (9*s - 110*a - 660*b - 924*c - 330*(d+1)) 22 x')
    (hy : adjacent (9*s - 110*a - 660*b - 924*c - 330*b) 22 y') :
    (-16 ≤ x' - x ∧ x' - x ≤ -14) ∧ (-1 ≤ y' - y ∧ y' - y ≤ 1) := by
  unfold run adjacent at h
  unfold adjacent at hx hy
  omega

theorem tap_nearest (s d : Int) : last s (d+1) = last s d - 15 := by
  unfold last store
  omega

theorem coefficient :
    (4:Rat) * (7/3) * (6/4) = 14 ∧
    (14:Rat) * (5/5) * (4/6) = 28/3 ∧ (28/3:Rat) * (3/7) * (2/8) = 1 ∧
    b₇ 1 ≠ b₇ (28/3) := by decide +kernel

theorem exact_control :
    b₃ = -1/30 ∧ b₅ = 1/42 ∧ b₇ (28/3) = b₃ ∧
    b₉ (b₇ (28/3)) = 5/66 ∧ b₉ b₃ = 5/66 := by decide +kernel

#print axioms tap
#print axioms tap_nearest
#print axioms coefficient
#print axioms exact_control
#print axioms margin
#print axioms decimal_grid
#print axioms wrong_column_wins
#print axioms sharp
#print axioms other_grid
#print axioms nearest_run
#print axioms shift
#print axioms six_places
#print axioms first_six
#print axioms four_places

end NoteG

