import Mathlib

/-!
# The Department of Finished Mathematics
A parody by Chris Pang and Hearthline, followed by a set-theory exercise.
Only the department's press release is fictional.
-/
namespace FinishedMath

/-- Exhibit A. The original conclusion has been supplied as an argument. -/
theorem consciousness_is_resolved (ConsciousnessIsResolved : Prop)
    (as_previously_established : ConsciousnessIsResolved) : ConsciousnessIsResolved :=
  as_previously_established

#check consciousness_is_resolved
#print axioms consciousness_is_resolved

theorem two_equals_three : (2 : ℕ) = 3 → (2 : ℕ) = 3 :=
  consciousness_is_resolved ((2 : ℕ) = 3)

theorem accounts_department : (2 : ℕ) ≠ 3 := by decide

#print axioms two_equals_three
#print axioms accounts_department

/-- Exhibit B. No hypothesis about the question. What counts as resolved? -/
def Resolved (P : Prop) : Prop := ∃! b : Bool, b = true ↔ P

theorem resolved_iff (P : Prop) : Resolved P ↔ P ∨ ¬P := by
  constructor
  · rintro ⟨b,h,_⟩
    cases b with
    | false => exact .inr (fun hp => Bool.noConfusion (h.mpr hp))
    | true => exact .inl (h.mp rfl)
  · rintro (yes|no)
    · exact ⟨true, iff_of_true rfl yes, fun _ h => h.mpr yes⟩
    · refine ⟨false, iff_of_false (by decide) no, ?_⟩
      intro b h
      cases b with
      | false => rfl
      | true => exact (no (h.mp rfl)).elim

theorem no_fine_print (P : Prop) : Resolved P :=
  (resolved_iff P).mpr (Classical.em P)

theorem both_stamped (P : Prop) : Resolved P ∧ Resolved (¬P) :=
  ⟨no_fine_print P, no_fine_print (¬P)⟩

theorem resolved_does_not_mean_yes : ¬ (∀ P : Prop, Resolved P → P) :=
  fun promote => promote False (no_fine_print False)

#print axioms resolved_iff
#print axioms no_fine_print
#print axioms both_stamped
#print axioms resolved_does_not_mean_yes

variable {Item Label : Type*}

/-- Keep which membership questions were resolved. Discard the actual answers. -/
def stamp (A : Set Item) : Set Item := {i | Resolved (i ∈ A)}

theorem all_green (A : Set Item) : stamp A = Set.univ := by
  ext i
  exact iff_of_true (no_fine_print (i ∈ A)) (Set.mem_univ i)

/-- The status sheet determines every subset exactly in the empty office. -/
theorem decoder_iff_empty :
    (∃ readBack : Set Item → Set Item, ∀ A, readBack (stamp A) = A) ↔ IsEmpty Item := by
  constructor
  · rintro ⟨readBack,h⟩
    refine ⟨fun i => ?_⟩
    have e : (∅ : Set Item) = Set.univ := by
      calc
        ∅ = readBack (stamp ∅) := (h ∅).symm
        _ = readBack (stamp Set.univ) := by rw [all_green, all_green]
        _ = Set.univ := h Set.univ
    exact Set.notMem_empty i (e.symm ▸ Set.mem_univ i)
  · intro h
    exact ⟨fun _ => ∅, fun _ => Set.ext fun i => (h.false i).elim⟩

/-- Keeping the polarity of each answer instead recovers the original subset. -/
theorem keep_answers (A : Set Item) (answers : Item → Bool)
    (correct : ∀ i, answers i = true ↔ i ∈ A) :
    {i | answers i = true} = A := Set.ext correct

#print axioms all_green
#print axioms decoder_iff_empty
#print axioms keep_answers

/-! ## The day we filed the receipt
One row per subset of Item. Each row gets one new entry.
The policy may choose that entry independently for every old subset. -/

def old (B : Set (Option Item)) : Set Item := {x | some x ∈ B}

def file (policy : Set Item → Prop) (A : Set Item) : Set (Option Item)
  | none => policy A
  | some x => x ∈ A

theorem preserved (policy : Set Item → Prop) (A : Set Item) :
    old (file policy A) = A := rfl

theorem on_file (policy : Set Item → Prop) (B : Set (Option Item)) :
    B ∈ Set.range (file policy) ↔ (none ∈ B ↔ policy (old B)) := by
  constructor
  · rintro ⟨A,rfl⟩
    exact Iff.rfl
  · intro h
    refine ⟨old B, Set.ext ?_⟩
    rintro (_ | x)
    · exact h.symm
    · exact Iff.rfl

/-- Reverse just the receipt decision. This pairs the old rows bijectively
with every missing subset of the enlarged domain. -/
def missing (policy : Set Item → Prop) :
    Set Item ≃ {B : Set (Option Item) // B ∉ Set.range (file policy)} where
  toFun A := ⟨file (fun S => ¬policy S) A, by
    rw [on_file]
    change ¬ (¬policy A ↔ policy A)
    exact fun h => iff_not_self h.symm⟩
  invFun B := old B.val
  left_inv _ := rfl
  right_inv B := by
    apply Subtype.ext
    apply Set.ext
    rintro (_ | x)
    · change (¬policy (old B.val) ↔ none ∈ B.val)
      have h := B.property
      rw [on_file] at h
      tauto
    · exact Iff.rfl

open Classical in
theorem how_many [Fintype Item] (policy : Set Item → Prop) :
    Fintype.card {B : Set (Option Item) // B ∉ Set.range (file policy)} =
      2 ^ Fintype.card Item := by
  rw [← Fintype.card_congr (missing policy), Fintype.card_set]

open Classical in
theorem seventeen (policy : Set (Fin 17) → Prop) :
    Fintype.card (Set (Fin 17)) = 131072 ∧
    Fintype.card (Set (Option (Fin 17))) = 262144 ∧
    Fintype.card {B : Set (Option (Fin 17)) // B ∉ Set.range (file policy)} = 131072 := by
  rw [Fintype.card_set, Fintype.card_set, Fintype.card_option, how_many, Fintype.card_fin]
  decide

#print axioms preserved
#print axioms on_file
#print axioms missing
#print axioms how_many
#print axioms seventeen

/-! ## File the labels too
The diagonal can preserve any requested answers on all original items. -/

def lastPage (book : Label → Set (Item ⊕ Label)) (A : Set Item) : Set (Item ⊕ Label)
  | .inl i => i ∈ A
  | .inr l => Sum.inr l ∉ book l

theorem same_old_missing (book : Label → Set (Item ⊕ Label)) (A : Set Item) :
    (∀ i, Sum.inl i ∈ lastPage book A ↔ i ∈ A) ∧
    lastPage book A ∉ Set.range book := by
  refine ⟨fun _ => Iff.rfl, ?_⟩
  rintro ⟨l,e⟩
  have clash : Sum.inr l ∈ book l ↔ Sum.inr l ∈ lastPage book A := by rw [e]
  exact iff_not_self clash

/-- The familiar case where the labels themselves are the entire domain. -/
theorem no_final_catalogue (book : Item → Set Item) : ¬ Function.Surjective book :=
  Function.cantor_surjective book

#print axioms same_old_missing
#print axioms no_final_catalogue
end FinishedMath
