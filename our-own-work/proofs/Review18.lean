import Experiments.Pal24Continuation
import Experiments.Pal24SourcePath
import Experiments.Pal24NestedAccount

/-!
External review client for Christopher D. Pang's PAL Lean Audit, 81eeea6.
It imports the actual B1–B3 modules. This is a review of the predicates,
without changing the recorded tests, source decisions, or open obligations.
-/
namespace Review18

namespace Continuation
open Experiments.Pal24Continuation

/-- A nonidentity work projection can still reflect total equality on the
    admitted states. The second coordinate is determined there. -/
def allowed (s : Nat × Nat) : Prop := s.2 = s.1 + 1

theorem nonidentity_suffices (s t : Nat × Nat) (hs : allowed s) (ht : allowed t)
    (h : s.1 = t.1) : s = t := by
  exact Prod.ext h (hs.trans ((congrArg (· + 1) h).trans ht.symm))

theorem domain_needed :
    (2, 3).1 = (2, 4).1 ∧ (2, 3) ≠ (2, 4) ∧ ¬ allowed (2, 4) := by
  unfold allowed
  decide

/-- If an aperture really is narrower, a common finite suffix can still be tested.
    The two directions of the equivalence quantify over exactly the named inputs. -/
theorem exact_observation_requirement (p : TransitionProfile) (s t : p.State) :
    continuationEquivalent p s t ↔
      p.observe s = p.observe t ∧
      ∀ a, p.admits a → continuationEquivalent p (p.step s a) (p.step t a) := by
  constructor
  · intro h
    refine ⟨h [] (by simp [admissibleSuffix]), ?_⟩
    intro a ha suffix hs
    apply h (a :: suffix)
    intro x hx
    rcases List.mem_cons.mp hx with he | hx'
    · exact he.symm ▸ ha
    · exact hs x hx'
  · rintro ⟨h, k⟩ (_ | ⟨a, tail⟩) hs
    · exact h
    · exact k a (hs a (by simp)) tail (fun x hx => hs x (List.mem_cons_of_mem a hx))

end Continuation

namespace Path
open Experiments.Pal24SourcePath

/-- The source, channels, task, version, event IDs, predecessor and supplied
    evidence stay fixed. Record the exact additive chain for the two values. -/
def pair (a b : Nat) : List PathRecord :=
  [{sampleFirst with value := a, after := 0 + a},
   {sampleSecond with before := 0 + a, value := b, after := 0 + a + b}]

theorem original : pair 2 3 = sampleRecords := rfl

/-- All thirteen check results remain the same. -/
theorem all_checks (a b : Nat) :
    fullAudit sampleContext (pair a b) = fullAudit sampleContext sampleRecords := by
  simp [fullAudit, historyChecks, historyChecksFrom, coverageCheck, pair, sampleRecords,
    recordChecks, transitionLinkCheck, contentCheck, knownStep, orderCheck, sampleContext,
    sampleFirst, sampleSecond, associationCheck, applicabilityCheck]

theorem exact_replay (a b : Nat) :
    checkedReplay sampleContext (pair a b) =
      (fullAudit sampleContext sampleRecords, .yes, some (a + b)) := by
  unfold checkedReplay
  rw [all_checks]
  simp only [positive_history_admitted, if_true]
  simp [replayStored, pair]

theorem indistinguishable_iff (a b c d : Nat) :
    checkedReplay sampleContext (pair a b) = checkedReplay sampleContext (pair c d) ↔
      a + b = c + d := by simp [exact_replay]

theorem balanced_edit :
    checkedReplay sampleContext sampleRecords = checkedReplay sampleContext (pair 1 4) ∧
    sampleRecords.map PathRecord.value ≠ (pair 1 4).map PathRecord.value := by
  decide +kernel

/-- The repair pins an external first value and the expected terminal total.
    Within this fixed two-event model that suffices to identify both values. -/
theorem bind_one_more (a b c d : Nat) (first : a = c)
    (same : checkedReplay sampleContext (pair a b) = checkedReplay sampleContext (pair c d)) :
    (a,b) = (c,d) := by
  subst c
  exact Prod.ext rfl (Nat.add_left_cancel ((indistinguishable_iff a b a d).mp same))

theorem distinguishable_inputs (a b c d : Nat) :
    pair a b = pair c d → a = c ∧ b = d := by
  intro h
  have hv := congrArg (List.map PathRecord.value) h
  simpa [pair] using hv

/-- The selected index is recoverable from the records, even though each replay
    returns exactly the original vector of checks and the same terminal state. -/
theorem every_split (n : Nat) (i : Fin (n+1)) :
    checkedReplay sampleContext (pair i.val (n - i.val)) =
      (fullAudit sampleContext sampleRecords, .yes, some n) := by
  rw [exact_replay, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]

theorem split_injective (n : Nat) :
    Function.Injective (fun i : Fin (n+1) => pair i.val (n - i.val)) := by
  intro i j h
  exact Fin.ext (distinguishable_inputs _ _ _ _ h).1

theorem split_complete (n a b : Nat) (h : a + b = n) :
    ∃! i : Fin (n+1), pair i.val (n - i.val) = pair a b := by
  refine ⟨⟨a, by omega⟩, ?_, ?_⟩
  · change pair a (n-a) = pair a b
    rw [show n - a = b by omega]
  · intro i hi
    exact Fin.ext (distinguishable_inputs _ _ _ _ hi).1

theorem vector_size : (fullAudit sampleContext sampleRecords).length = 13 := rfl

end Path

namespace Costs
open Experiments.Pal24NestedAccount

/-- Event 2 moves from the left child to the parent. Both children remain.
    This keeps the entire *ordered* flat list, not just the sum. -/
def moved : Account :=
  .branch .credit 2 [.known 1 3, .known 2 5] (.leaf .credit 0 []) (.leaf .credit 0 [.known 3 7])

def parentOnly : Account → List Charge
  | .leaf _ _ charges | .branch _ _ charges _ _ => charges

theorem same_flat_different_owner :
    accepted twoLevel ∧ accepted moved ∧
    flattenEvents twoLevel = flattenEvents moved ∧
    structuralAggregate twoLevel = some 15 ∧ structuralAggregate moved = some 15 ∧
    parentOnly twoLevel ≠ parentOnly moved := by
  refine ⟨twoLevel_accepted, ?_, rfl, rfl, rfl, ?_⟩
  · simp [accepted, moved, noUnknown, uniqueAttribution, eventIds, flattenEvents,
      compatibleUnit, completeChildren, chargeValue, chargeId, accountUnit]
  · decide +kernel

/-- A projection retaining the owner path per event. Leaf IDs are unnecessary
    for this question. Empty children would require a separate shape record. -/
def owned : Account → List (List Bool × Charge)
  | .leaf _ _ events => events.map (fun e => ([], e))
  | .branch _ _ events l r =>
      events.map (fun e => ([], e)) ++
      (owned l).map (fun (p,e) => (false :: p, e)) ++
      (owned r).map (fun (p,e) => (true :: p, e))

theorem forgetting_paths (a : Account) :
    (owned a).map Prod.snd = flattenEvents a := by
  induction a with
  | leaf u k e => simp [owned, flattenEvents, List.map_map, Function.comp_def]
  | branch u k e l r ihl ihr =>
    simp [owned, flattenEvents, List.map_map, Function.comp_def, ← ihl, ← ihr]

theorem repair_separates : owned twoLevel ≠ owned moved := by decide +kernel
end Costs

#print axioms Continuation.nonidentity_suffices
#print axioms Continuation.domain_needed
#print axioms Continuation.exact_observation_requirement
#print axioms Path.original
#print axioms Path.all_checks
#print axioms Path.exact_replay
#print axioms Path.indistinguishable_iff
#print axioms Path.balanced_edit
#print axioms Path.bind_one_more
#print axioms Path.distinguishable_inputs
#print axioms Path.every_split
#print axioms Path.split_injective
#print axioms Path.split_complete
#print axioms Path.vector_size
#print axioms Costs.same_flat_different_owner
#print axioms Costs.forgetting_paths
#print axioms Costs.repair_separates
end Review18
