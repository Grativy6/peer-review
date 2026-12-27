import Std

/- One warning bit and one untreated failure bit per trial.
   A hit means both bits are set. Any table of these counts is realized
   by listing its four cells in order with the stated multiplicities.
   This concerns counts. It says nothing about timing or causal benefit. -/
namespace Alarm

def Fits (n warnings failures hits : Nat) : Prop :=
  ∃ falseAlarms misses quiet : Nat,
    warnings = hits + falseAlarms ∧
    failures = hits + misses ∧
    n = hits + falseAlarms + misses + quiet

theorem sharp (n a f h : Nat) :
    Fits n a f h ↔ max 0 (a + f - n) ≤ h ∧ h ≤ min a f := by
  constructor
  · rintro ⟨x, y, z, ha, hf, hn⟩
    omega
  · intro bounds
    exact ⟨a - h, f - h, n + h - (a + f), by omega⟩

/-- Exactly when the two marginal counts determine the number of hits. -/
theorem determined_iff (n a f : Nat) (ha : a ≤ n) (hf : f ≤ n) :
    (∃ h, Fits n a f h ∧ ∀ k, Fits n a f k → k = h) ↔
      a = 0 ∨ a = n ∨ f = 0 ∨ f = n := by
  constructor
  · rintro ⟨h, _, unique⟩
    have low := unique (a + f - n) ((sharp ..).2 (by omega))
    have high := unique (min a f) ((sharp ..).2 (by omega))
    omega
  · intro edge
    refine ⟨min a f, (sharp ..).2 (by omega), ?_⟩
    intro h hh
    rw [sharp] at hh
    omega

/-- With one warning and one failure the very same totals permit both scores. -/
theorem pumps : Fits 2 1 1 0 ∧ Fits 2 1 1 1 :=
  ⟨⟨1, 1, 0, rfl, rfl, rfl⟩, ⟨0, 0, 1, rfl, rfl, rfl⟩⟩

#print axioms sharp
#print axioms determined_iff
#print axioms pumps
end Alarm
