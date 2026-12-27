import Fork
import Split
import Finish
import Tape
import Gap

/-! Downstream tests. No local proof tactics, except reducing a small
rational example, are needed to use the results. -/
open Nat.Partrec (Code)
open Nat.Partrec.Code FirstDigit Filter Topology

example : ∃ f, Computable f ∧ Describes f := description

example (f : Code → Code) (h : Computable f) (ok : Describes f) :
    ¬ ∃ read : Code →. Bool, Partrec read ∧
      ∀ c, read (f c) = Part.some (decide (target c < 1/2)) :=
  no_program_reader f h ok

example : ∃ f : Code → Code, Computable f ∧ ∀ c, Fork.Presents (f c) c := Fork.equipped

example : ¬ ∃ convert : Code →. Code, Partrec convert ∧
    ∀ c d, Fork.Presents d c → ∃ out i,
      convert d = Part.some out ∧ eval out 0 = Part.some i ∧ Fork.Fits (Fork.value c) i :=
  Fork.no_flexible_compiler

example (r : ℝ) (h : 0 ≤ r) (h' : r ≤ 1) :
    TwoDoors.Possible 1 (r/2) r ↔ 2/3 ≤ r := TwoDoors.two_thirds h h'

example (w : ℝ) (hw : 0 < w) (hd : w ≤ 1) :
    ¬ TwoDoors.Possible 1 w (1/2) := TwoDoors.no_room w hw hd

example (p : Tail.Input) (x : ℝ) (h : Tail.Brackets p x) :
    Tendsto (fun n => (Tail.header p : ℝ) + Tail.center (Tail.bit (Tail.residual p)) n)
      atTop (𝓝 x) := Tail.uniform_stream h

example : (List.range 5).map (Tail.bit (fun _ => 1/2)) =
    [true, false, true, false, true] := by decide +kernel

example (k : ℕ) (hk : 0 < k) (w : ℝ) :
    Tail.Commits k w ↔ w ≤ 2*(2/3:ℝ)^k := Tail.safe_block k hk w

example : Tail.Commits 174 ((1/2:ℝ)^101) ∧ ¬ Tail.Commits 175 ((1/2:ℝ)^101) :=
  Tail.at_100

open Tail.Tape

example : Works (early false) 174 ∧ (∀ b, ¬ Works (early b) 175) := ⟨early_ok,blocked⟩

example : Works plan 176 ∧ (∀ w, ¬ Works w 177) := ⟨planned,too_far⟩

example (l r : ℝ) (a : -2 ≤ l) (b : l ≤ r) (c : r ≤ 2) (w : ℕ → Bool) (k : ℕ)
    (h : Tail.Keeps l r w (k+2)) : Tail.Keeps l r (Tail.toward l r) k :=
  Tail.within_two a b c h

example : Tail.Keeps (-10/81) (54/81) Tail.smallTape 4 ∧
    (∀ w, ¬ Tail.Keeps (-10/81) (54/81) w 5) := Tail.exact_gap.2.2
