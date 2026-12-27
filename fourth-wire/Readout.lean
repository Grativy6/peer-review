import Faces

/-! What a logic analyzer sees without the intended bit. On a trial
the correct bit U is one with probability b independently of the four
flags. Raw taps X,Y,Z are U XOR the first three flags. Q is the final
output, including the flip. The same flag law applies for either U. -/
noncomputable section
namespace Voter

def readout (b : ℝ) (w : Table) : Table := fun x y z q =>
  let v := vote x y z ^^ q
  (1-b)*w x y z v + b*w (!x) (!y) (!z) v

theorem invert (u a b c v : Bool) :
    let x := u ^^ a
    let y := u ^^ b
    let z := u ^^ c
    let q := vote x y z ^^ v
    ((u ^^ x, u ^^ y, u ^^ z, vote x y z ^^ q) = (a,b,c,v)) := by
  cases u <;> cases a <;> cases b <;> cases c <;> cases v <;> rfl

theorem readout_total (b : ℝ) (w : Table) : total (readout b w) = total w := by
  norm_num [total,readout,vote];ring

theorem readout_law {b : ℝ} (hb : 0 ≤ b) (b1 : b ≤ 1) {w : Table} (h : Law w) :
    Law (readout b w) := by
  refine ⟨?_,(readout_total ..).trans h.2⟩
  intro x y z q
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr b1) (h.1 ..)) (mul_nonneg hb (h.1 ..))

/-- 1 if the three raw copies split, 0 if unanimous. -/
def divided (x y z : Bool) : Bool := (x ^^ y) || (y ^^ z)

/-- Count when the output bit equals the split flag. -/
def counter : Table := fun x y z q => if q = divided x y z then 1 else 0

theorem sign_test (x y z q : Bool) :
    alt x y z (vote x y z ^^ q) = if q = divided x y z then 1 else -1 := by
  cases x <;> cases y <;> cases z <;> cases q <;> rfl

theorem reflect (x y z v : Bool) : alt (!x) (!y) (!z) v = - alt x y z v := by
  cases x <;> cases y <;> cases z <;> cases v <;> norm_num [alt,parity]

theorem change_row (w : Table) (b t : ℝ) (x y z q : Bool) :
    readout b (shift w t) x y z q = readout b w x y z q +
      (if q = divided x y z then 1 else -1)*((1-2*b)*t) := by
  simp only [readout,shift,reflect,sign_test]
  ring

theorem Same.balanced {s w : Table} (h : Same s w) :
    readout (1/2) s = readout (1/2) w := by
  rw [h.classify]
  funext x y z q
  rw [change_row]
  ring

/-- A real score applied to each row. A deterministic yes/no counter
is the special case of a zero/one score. -/
def rate (f : Table) (b : ℝ) (w : Table) :=
  total fun x y z q => f x y z q * readout b w x y z q

def eight (g : Bool → Bool → Bool → ℝ) :=
  g false false false + g false false true + g false true false + g false true true +
  g true false false + g true false true + g true true false + g true true true

def contrast (f : Table) : ℝ :=
  eight fun x y z => f x y z (divided x y z) - f x y z (!(divided x y z))

theorem change_rate (f : Table) (w : Table) (b t : ℝ) :
    rate f b (shift w t) = rate f b w + contrast f * ((1-2*b)*t) := by
  simp only [rate,total,change_row,contrast,eight]
  norm_num [divided]
  ring

theorem counter_contrast : contrast counter = 8 := by
  norm_num [counter,contrast,eight,divided]

theorem Same.difference {s w : Table} (h : Same s w) (b : ℝ) :
    rate counter b s - rate counter b w = 2*(1-2*b)*(risk s-risk w) := by
  rw [h.classify,change_rate,counter_contrast,effect]
  ring

theorem Same.one_counter {s w : Table} (h : Same s w) {b : ℝ} (hb : b ≠ 1/2) :
    rate counter b s = rate counter b w ↔ s = w := by
  constructor
  · intro e
    have d := h.difference b
    rw [e,sub_self] at d
    have nz : 2*(1-2*b) ≠ 0 := by intro he;apply hb;linarith
    exact h.identify (sub_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_left nz))
  · rintro rfl; rfl

theorem Same.visibility {s w : Table} (h : Same s w) (b : ℝ) :
    readout b s = readout b w ↔ b = 1/2 ∨ s = w := by
  constructor
  · intro k
    by_cases hb : b = 1/2
    · exact Or.inl hb
    · exact Or.inr ((h.one_counter hb).mp (by unfold rate;rw [k]))
  · rintro (rfl|rfl)
    · exact h.balanced
    · rfl

#print axioms invert
#print axioms readout_law
#print axioms sign_test
#print axioms change_row
#print axioms Same.balanced
#print axioms change_rate
#print axioms counter_contrast
#print axioms Same.difference
#print axioms Same.one_counter
#print axioms Same.visibility
end Voter
