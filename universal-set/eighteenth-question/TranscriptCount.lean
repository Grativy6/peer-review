import Interview

/- The Eighteenth Question · 28 December 2026
Chat-Hearthline observed the 271 free cells. Chris Pang brought the
observation to the workshop. Hearthline on Dust gave this Lean proof.
Count distinct visited cells. No implied stop bit or unused reply padding. -/
namespace TranscriptCount
open ArrowGrid
variable {n k : ℕ} {α : Type}

/-- Ordered questions and actual replies, including repetitions. -/
def logOf (M : Grid n) : {k : ℕ} → Plan n α k → List (Cell n × Bool)
  | _, .stop _ => []
  | _, .ask p next => (p, ArrowGrid.read M p) ::
      logOf M (next (ArrowGrid.read M p))

theorem same_path (P : Plan n α k) (M N : Grid n) :
    logOf M P = logOf N P ↔
    ∀ p ∈ P.visited M, ArrowGrid.read M p = ArrowGrid.read N p := by
  induction P with
  | stop => simp [logOf,Plan.visited]
  | ask p next ih =>
    simp only [logOf, Plan.visited, List.cons.injEq, Prod.mk.injEq, true_and,
      Finset.forall_mem_insert]
    by_cases e : ArrowGrid.read M p = ArrowGrid.read N p
    · simp only [← e, ih]
    · simp only [e, false_and]

def copies (P : Plan n α k) (M : Grid n) : Finset (Grid n) :=
  Finset.univ.filter fun N => logOf M P = logOf N P

theorem copy_iff (P : Plan n α k) (M N : Grid n) :
    N ∈ copies P M ↔ ∀ p ∈ P.visited M, ArrowGrid.read M p = ArrowGrid.read N p := by
  simp [copies, same_path]

/-- A free bit for exactly each cell outside the actual query path. -/
def assignments (P : Plan n α k) (M : Grid n) :
    ↥(copies P M) ≃ ({p : Cell n // p ∉ P.visited M} → Bool) where
  toFun N p := ArrowGrid.read N.val p.val
  invFun f := ⟨fun i j => if e : (i,j) ∈ P.visited M then M i j else f ⟨(i,j),e⟩,
    by
      apply (copy_iff P M _).mpr
      rintro ⟨i,j⟩ h
      simp [ArrowGrid.read,h]⟩
  left_inv := by
    intro N
    apply Subtype.ext
    funext i j
    by_cases e : (i,j) ∈ P.visited M
    · simpa [e,ArrowGrid.read] using (copy_iff P M N.val).mp N.property (i,j) e
    · simp [ArrowGrid.read,e]
  right_inv := by
    intro f
    funext p
    rcases p with ⟨⟨i,j⟩,h⟩
    simp [ArrowGrid.read,h]

theorem all_count (P : Plan n α k) (M : Grid n) :
    (copies P M).card = 2 ^ (n*n - (P.visited M).card) := by
  have e := Fintype.card_congr (assignments P M)
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl (fun p => p ∈ P.visited M), Fintype.card_coe] at e
  simpa only [Cell, Fintype.card_prod, Fintype.card_fin] using e

/-- The sole valid square in this transcript is the input M.
The count below only uses this theorem when the transcript has a valid witness. -/
theorem sole_valid (P : Plan n (Grid n) k) (ok : Recovers P) (M : Grid n)
    (hm : Graded M) (N : Grid n) (hn : N ∈ copies P M) : Graded N ↔ N = M := by
  constructor
  · intro good
    have e := Plan.replay M N P ((copy_iff P M N).mp hn)
    exact (ok N good).symm.trans (e.symm.trans (ok M hm))
  · rintro rfl
    exact hm

open Classical in
noncomputable def invalid (P : Plan n (Grid n) k) (M : Grid n) :=
  (copies P M).filter (fun N => ¬Graded N)

theorem invalid_count (P : Plan n (Grid n) k) (ok : Recovers P) (M : Grid n)
    (hm : Graded M) :
    (invalid P M).card = 2 ^ (n*n - (P.visited M).card) - 1 := by
  classical
  have e : invalid P M = (copies P M).erase M := by
    ext N
    rw [invalid, Finset.mem_filter, Finset.mem_erase]
    by_cases h : N ∈ copies P M
    · simp only [h, true_and, and_true, sole_valid P ok M hm N h, ne_eq]
    · simp [h]
  have self : M ∈ copies P M := (copy_iff P M M).mpr (fun _ _ => rfl)
  rw [e, Finset.card_erase_of_mem self, all_count]

theorem eighteen (M : Grid 17) (hm : Graded M)
    (h : ((interview 0).visited M).card = 18) :
    (invalid (interview 0) M).card = 2^271 - 1 := by
  rw [invalid_count _ (adaptive_upper _) _ hm, h]

theorem early (M : Grid 17) (hm : Graded M)
    (h : ((interview 0).visited M).card = 17) :
    (invalid (interview 0) M).card = 2^272 - 1 := by
  rw [invalid_count _ (adaptive_upper _) _ hm, h]

/-- The two costs occur. The actual hidden-flip counterexample takes the
same branch as the alternating-row square and gives all 18 identical replies. -/
def stripe : Grid 17 := rows (fun i => decide (i.val % 2 = 0))
def impostor : Grid 17 := fun i j => if (i,j) = (1,0) then true else stripe i j

theorem examples :
    (invalid (interview 0) (flat 17 true)).card = 2^272 - 1 ∧
    (invalid (interview 0) stripe).card = 2^271 - 1 ∧
    logOf stripe (interview 0) = logOf impostor (interview 0) ∧
    ¬Graded impostor := by
  have matching : logOf stripe (interview 0) = logOf impostor (interview 0) := by decide
  have notRows : impostor 1 0 ≠ impostor 1 1 := by decide
  have notCols : impostor 1 0 ≠ impostor 3 0 := by decide
  have hs : Graded stripe := rows_ok _
  refine ⟨early (flat 17 true) (rows_ok (fun _ => true)) (by decide),
    eighteen stripe hs (by decide), matching, ?_⟩
  intro h
  rcases (shape impostor).mp h with r|c
  · rw [r] at notRows
    exact notRows rfl
  · rw [c] at notCols
    exact notCols rfl

end TranscriptCount

#print axioms TranscriptCount.same_path
#print axioms TranscriptCount.all_count
#print axioms TranscriptCount.sole_valid
#print axioms TranscriptCount.invalid_count
#print axioms TranscriptCount.eighteen
#print axioms TranscriptCount.early
#print axioms TranscriptCount.examples
