prelude
import Init.Omega

/-
  The fourth run · Chris Pang with Hearthline
  A count-level audit of AutoformBench v1, Appendix G, Tables 9 and 10.
  Each task belongs to one repeat group: always solved (p), always failed
  (f), or mixed (m). The original run has h successes. No independence or
  probability assumptions. Nat subtraction truncates at zero.
-/
namespace FourthRun

-- a, b, c count original successes inside p, f, m respectively.
-- The agreement count is a plus the failures in the always-failed group.
def Possible (p f m h k : Nat) : Prop :=
  ∃ a b c : Nat, a ≤ p ∧ b ≤ f ∧ c ≤ m ∧ a + b + c = h ∧ a + (f - b) = k

def lower (_p f m h : Nat) := (h - (f + m)) + (f - h)
def upper (p f m h : Nat) := min p h + min f (p + f + m - h)

theorem bounds {p f m h k : Nat} (hw : Possible p f m h k) :
    lower p f m h ≤ k ∧ k ≤ upper p f m h := by
  obtain ⟨a, b, c, ha, hb, hc, hh, hk⟩ := hw
  unfold lower upper
  constructor <;> omega

-- Fill the always-failed group first, then the mixed group, then the rest.
theorem attainLower (p f m h : Nat) (hh : h ≤ p + f + m) :
    Possible p f m h (lower p f m h) := by
  unfold lower
  refine ⟨h - (f + m), min f h, min m (h - f), ?_, ?_, ?_, ?_, ?_⟩ <;> omega

-- Reverse the filling order to maximize agreement.
theorem attainUpper (p f m h : Nat) (hh : h ≤ p + f + m) :
    Possible p f m h (upper p f m h) := by
  unfold upper
  refine ⟨min p h, h - (p + m), min m (h - p), ?_, ?_, ?_, ?_, ?_⟩ <;> omega

-- A single mixed slot suffices to remove any parity obstruction.
theorem spectrum (p f m h k : Nat) (hm : 0 < m) (hh : h ≤ p + f + m) :
    Possible p f m h k ↔ lower p f m h ≤ k ∧ k ≤ upper p f m h := by
  constructor
  · exact bounds
  · intro hk
    unfold lower upper at hk
    let a := max (k - f) ((h + k + 1 - (f + m)) / 2)
    let b := f + a - k
    refine ⟨a, b, h - (a + b), ?_, ?_, ?_, ?_, ?_⟩ <;> omega

-- Without mixed slots, agreement can skip integers.
theorem noMixedGap : Possible 1 1 0 1 0 ∧ ¬ Possible 1 1 0 1 1 ∧ Possible 1 1 0 1 2 := by
  refine ⟨⟨0, 1, 0, by decide⟩, ?_, ⟨1, 0, 0, by decide⟩⟩
  intro hw
  obtain ⟨a, b, c, ha, hb, hc, hh, hk⟩ := hw
  omega

-- pass@3 counts the union. Unanimous counts both kinds of stable outcome.
theorem fromTotals (p f m n u s : Nat)
    (hn : n = p + f + m) (hu : u = p + m) (hs : s = p + f) :
    p = s - (n - u) ∧ f = n - u ∧ m = n - s := by
  omega

-- Table 9 historical successes are 37+6 (Sol) and 37+1 (Gemini).
-- Table 10 determines the group sizes via fromTotals. Per-run feasibility
-- is checked separately by the accompanying Python enumeration.
theorem sol (k : Nat) : Possible 42 27 3 (37 + 6) k ↔ 13 ≤ k ∧ k ≤ 69 := by
  exact spectrum 42 27 3 (37 + 6) k (by decide) (by decide)

theorem gemini (k : Nat) : Possible 36 33 3 (37 + 1) k ↔ 2 ≤ k ∧ k ≤ 69 := by
  exact spectrum 36 33 3 (37 + 1) k (by decide) (by decide)

-- Connect the numerical cases directly to the reported panel, pass@3
-- and unanimity counts. The union of the three repeats has size p + m.
theorem solFromTable (p f m k : Nat)
    (hn : 72 = p + f + m) (hu : 45 = p + m) (hs : 69 = p + f) :
    Possible p f m (37 + 6) k ↔ 13 ≤ k ∧ k ≤ 69 := by
  obtain ⟨hp, hf, hm⟩ := fromTotals p f m 72 45 69 hn hu hs
  rw [hp, hf, hm]
  exact sol k

theorem geminiFromTable (p f m k : Nat)
    (hn : 72 = p + f + m) (hu : 39 = p + m) (hs : 69 = p + f) :
    Possible p f m (37 + 1) k ↔ 2 ≤ k ∧ k ≤ 69 := by
  obtain ⟨hp, hf, hm⟩ := fromTotals p f m 72 39 69 hn hu hs
  rw [hp, hf, hm]
  exact gemini k

#check bounds
#check attainLower
#check attainUpper
#check spectrum
#check noMixedGap
#check fromTotals
#check sol
#check gemini
#check solFromTable
#check geminiFromTable
end FourthRun
