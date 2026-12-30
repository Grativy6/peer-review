import Std

/-! Eight synthetic next-reading forecasts. All probabilities refer to a hit
    (absolute error ≤ 1). Probability levels are 25% and 75%. Exact finite
    frequencies are not claims about the data-generating process. -/
namespace EightTrials

abbrev Trial := Nat × Nat
abbrev Log := List (Trial × Bool)

/-- First coordinate is the common point forecast, second is the later reference. -/
def trials : List Trial :=
  [(12,12), (9,10), (16,18), (11,8), (14,16), (8,7), (17,17), (10,13)]

def hit (t : Trial) : Bool := decide (t.1 ≤ t.2 + 1 ∧ t.2 ≤ t.1 + 1)
def hits (l : Log) := (l.filter fun r => hit r.1).length
def high (l : Log) := (l.filter fun r => r.2).length
def joint (l : Log) := (l.filter fun r => r.2 && hit r.1).length
def lowHits (l : Log) := (l.filter fun r => !r.2 && hit r.1).length

/-- 16 times the sum of squared probability errors against the binary event. -/
def loss : Log → Nat
  | [] => 0
  | r :: rest => (if r.2 == hit r.1 then 1 else 9) + loss rest

theorem accounting (l : Log) :
    lowHits l + joint l = hits l ∧ joint l ≤ high l ∧
    loss l + 16 * joint l = l.length + 8 * (high l + hits l) := by
  induction l with
  | nil => decide
  | cons r rest ih =>
    rcases r with ⟨t,b⟩
    unfold hits joint lowHits high at *
    cases b <;> cases h : hit t <;>
      simp [loss,h] at * <;> omega

/-- The view includes every point prediction and reference, in order, plus
    the high-count for each half. The allocation of probabilities is removed. -/
def view (l : Log) : List Trial × Nat × Nat :=
  (l.map Prod.fst, high (l.take 4), high (l.drop 4))

def common : List Trial × Nat × Nat := (trials,2,2)

theorem totals {l : Log} (h : view l = common) :
    l.length = 8 ∧ hits l = 4 ∧ high l = 4 := by
  have t : l.map Prod.fst = trials := congrArg Prod.fst h
  have a : high (l.take 4) = 2 := congrArg (fun x => x.2.1) h
  have b : high (l.drop 4) = 2 := congrArg (fun x => x.2.2) h
  have q : high l = high (l.take 4) + high (l.drop 4) := by
    unfold high
    rw [← List.length_append, ← List.filter_append, List.take_append_drop]
  have m := congrArg List.length t
  rw [List.length_map] at m
  refine ⟨m, ?_, by omega⟩
  have eq (xs : Log) : hits xs = ((xs.map Prod.fst).filter hit).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold hits at *
      cases hz : hit x.1 <;> simp [hz,ih]
  rw [eq,t]
  decide

def dist (a b : Nat) := (a-b) + (b-a)

/-- On the domain of the first card, 8 times the weighted absolute gap.
    Three hits are expected in the 75% group and one in the 25% group. -/
def gap8 (l : Log) := dist (joint l) 3 + dist (lowHits l) 1

theorem sufficient {l : Log} (h : view l = common) :
    joint l ≤ 4 ∧ lowHits l = 4 - joint l ∧
    gap8 l = 2 * dist (joint l) 3 ∧ loss l + 16 * joint l = 72 := by
  have t := totals h
  have m := accounting l
  unfold gap8 dist
  omega

theorem calibrated_iff {l : Log} (h : view l = common) :
    gap8 l = 0 ↔ joint l = 3 := by
  have t := sufficient h
  unfold dist at t
  omega

def a : Log := trials.zip [false,true,true,false,false,true,true,false]
def b : Log := trials.zip [false,false,true,true,false,false,true,true]

theorem identical_view : view a = common ∧ view b = common := by decide
theorem paired : (joint a, lowHits a, gap8 a, loss a) = (3,1,0,24) ∧
    (joint b, lowHits b, gap8 b, loss b) = (1,3,4,56) := by decide

theorem comparison_unreadable (read : (List Trial × Nat × Nat) →
    (List Trial × Nat × Nat) → Bool) :
    ¬ ∀ x y : Log, view x = common → view y = common →
      (read (view x) (view y) = true ↔ gap8 x < gap8 y) := by
  intro h
  obtain ⟨ha,hb⟩ := identical_view
  have ab := (h a b ha hb).mpr (by decide)
  have ba : read (view b) (view a) ≠ true := fun e =>
    (by decide : ¬ gap8 b < gap8 a) ((h b a hb ha).mp e)
  rw [ha,hb] at ab ba
  exact ba ab

/-- All five joint counts occur without changing any retained field. -/
def witnesses : List Log :=
  [[false,false,true,true,true,false,false,true],
   [false,false,true,true,false,false,true,true],
   [true,false,true,false,true,true,false,false],
   [false,true,true,false,false,true,true,false],
   [true,true,false,false,false,true,true,false]].map trials.zip

theorem five_cases : witnesses.map view = [common,common,common,common,common] ∧
    witnesses.map joint = [0,1,2,3,4] ∧ witnesses.map gap8 = [6,4,2,0,2] ∧
    witnesses.map loss = [72,56,40,24,8] := by decide

/-- A one-place cyclic displacement turns A's probability stream into B's.
    This identity alone does not establish that any record was misaligned. -/
theorem shifted : (b.map Prod.snd) = (a.map Prod.snd).drop 7 ++
    (a.map Prod.snd).take 7 := by decide

#print axioms accounting
#print axioms totals
#print axioms sufficient
#print axioms calibrated_iff
#print axioms identical_view
#print axioms paired
#print axioms comparison_unreadable
#print axioms five_cases
#print axioms shifted
end EightTrials
