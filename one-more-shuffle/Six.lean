import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-! A small exact game. The marked card is 0. A word of five bits
describes the riffle of the remaining five cards after rebasing. -/
namespace Six

def labels := [0,1,2,3,4,5]
def pack := [1,2,3,4,5]
def move (p : List ℕ) := 0 :: (p.drop 2 ++ p.take 2)
def wind (p : List ℕ) := 1 + ([1,2,3,4].filter fun i => p.idxOf i > p.idxOf (i+1)).length

def dist (p : List ℕ) (i : ℕ) :=
  (p.idxOf ((i+1)%6) + 6 - p.idxOf i) % 6

def scores (p : List ℕ) :=
  labels.map fun i => dist p ((i+5)%6) + dist p i - 1

/-- Sixty is divisible by every possible size of a tied group. -/
def credit (p : List ℕ) :=
  let v := scores (move p)
  let x := v.headD 0
  let high := (v.filter fun y => y > x).length
  let tie := v.count x
  60 * min tie (3-high) / tie

def riff (word : ℕ) :=
  let digits := (List.range 5).map fun j => (word / 2^(4-j)) % 2
  (List.range 5).map fun j =>
    let bit := digits[j]?.getD 0
    let first := if bit = 1 then digits.count 0 else 0
    first + ((digits.take j).count bit) + 1

theorem tie_example : riff 9 = [1,4,2,3,5] ∧
    scores (move (riff 9)) = [6,6,3,3,6,6] ∧ credit (riff 9) = 45 := by
  decide

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem four_exceptions :
    ((List.range 32).filter fun i => credit (riff i) ≠ 60).map
      (fun i => (i,credit (riff i))) = [(9,45),(11,45),(24,30),(27,30)] := by
  decide +kernel

theorem one_shuffle :
    64 * ((List.range 32).map fun i => credit (riff i)).sum = 61 * (32*60) := by
  decide +kernel

def totals (w : ℕ) :=
  let ps := pack.permutations'.filter fun p => wind p = w
  (ps.length, (ps.map credit).sum)

theorem coverage : pack.permutations'.Nodup ∧
    ∀ p, p ∈ pack.permutations' ↔ p.Perm pack := by
  exact ⟨(List.permutations_perm_permutations' pack).nodup_iff.mp
    (List.nodup_permutations pack (by decide)), fun _ => List.mem_permutations'⟩

theorem table : [1,2,3,4,5].map totals =
    [(1,60),(26,1470),(66,1980),(26,90),(1,0)] := by
  decide +kernel

/-- Per-permutation anchored weights, normalized by 5 factorial. -/
noncomputable def weight (w x : ℝ) :=
  (1+(1-w)*x)*(1+(2-w)*x)*(1+(3-w)*x)*(1+(4-w)*x)*(1+(5-w)*x)/120

theorem polynomial (x : ℝ) :
    (60*weight 1 x + 1470*weight 2 x + 1980*weight 3 x + 90*weight 4 x)/60 =
    1/2 + (25*x - 13*x^3)/24 := by
  unfold weight
  ring

noncomputable def weighted (x : ℝ) :=
  (([1,2,3,4,5].map totals).zipWith (fun pair (i : ℕ) =>
    (pair.2 : ℝ) * weight i x) [1,2,3,4,5]).sum / 60

theorem exact_game (x : ℝ) :
    weighted x = 1/2 + (25*x - 13*x^3)/24 := by
  rw [weighted, table, ← polynomial]
  simp [List.zipWith, add_assoc]

end Six
