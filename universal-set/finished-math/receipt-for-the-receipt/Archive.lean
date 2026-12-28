import Histories

namespace Receipt
open FinishedMath
variable {I : Type}

private theorem same_choice {P Q R : Prop} (h : (¬(P ↔ R)) ↔ ¬(Q ↔ R)) : P ↔ Q := by
  by_cases hr : R <;> simp [hr] at h <;> tauto

/-- File every finite page. From its filing date onward, keep extending it
by the office policy, adding new pages in later rounds as needed. -/
def archive (p : Policy I) : Set (History I) :=
  {h | (deviations p h).Finite}

theorem eventually_follows (p : Policy I) (h : History I) :
    h ∈ archive p ↔ ∃ k, ∀ i ≥ k, h.page (i+1) = file (p i) (h.page i) := by
  change (deviations p h).Finite ↔ _
  constructor
  · intro finite
    obtain ⟨b,hb⟩ := finite.bddAbove
    refine ⟨b+1,fun i hi => (appended_iff p h i).mp ?_⟩
    intro e
    have : i ≤ b := hb e
    omega
  · rintro ⟨k,follows⟩
    apply (Set.finite_Iio k).subset
    intro i hi
    exact lt_of_not_ge fun e => (appended_iff p h i).mpr (follows i e) hi

/-- Every finite page is a possible past. Extend it without any further
deviations. This proves coverage for all pages, even unreachable ones
under the earlier fixed-label rule. -/
theorem extend_page (p : Policy I) (k : ℕ) (B : Page I k) :
    ∃ h : History I, h.page k = B ∧ ∀ i ≥ k, i ∉ deviations p h := by
  classical
  induction k with
  | zero =>
    change Set I at B
    exact ⟨follow p B,rfl,fun _ _ => by simp [clean]⟩
  | succ k ih =>
    obtain ⟨h,prev,later⟩ := ih (old B)
    let S : Set ℕ := {i | if i = k then ¬ (none ∈ B ↔ p k (old B))
                                     else i ∈ deviations p h}
    let x := write p (initial h) S
    have d : deviations p x = S := dates _ _ _
    have hx : x.page k = old B := by
      apply Eq.trans _ prev
      apply (prefix_iff p x h k).mpr
      refine ⟨rfl,fun i hi => ?_⟩
      rw [d]
      simp [S,hi.ne]
    refine ⟨x,?_,?_⟩
    · have b : (k ∈ deviations p x) ↔ ¬ (none ∈ B ↔ p k (old B)) := by
        rw [d]
        simp only [S,Set.mem_ofPred_eq,ite_true]
      change (¬ (bit x k ↔ p k (x.page k))) ↔ _ at b
      rw [hx] at b
      apply Set.ext
      change ∀ a : Option (Domain I k), a ∈ x.page (k+1) ↔ a ∈ B
      rintro (_ | a)
      · change bit x k ↔ none ∈ B
        exact same_choice b
      · change a ∈ old (x.page (k+1)) ↔ a ∈ old B
        rw [x.coherent,hx]
    · intro i hi
      rw [d]
      have ne : i ≠ k := by omega
      simpa [S,ne] using later i (by omega)

/-- A genuine quantifier swap test. Every finite page gets a permanent
witness. The witness may depend on k. -/
theorem every_page (p : Policy I) (k : ℕ) (B : Page I k) :
    ∃ h ∈ archive p, h.page k = B := by
  obtain ⟨h,e,stable⟩ := extend_page p k B
  exact ⟨h,(eventually_follows p h).mpr
    ⟨k,fun i hi => (appended_iff p h i).mp (stable i hi)⟩,e⟩

theorem countable_archive [Finite I] (p : Policy I) : (archive p).Countable := by
  classical
  let f := fun pair : Set I × Finset ℕ => write p pair.1 (pair.2 : Set ℕ)
  apply (Set.countable_range f).mono
  intro h hh
  have hf : (deviations p h).Finite := hh
  refine ⟨(initial h,hf.toFinset),unique p _ h rfl ?_⟩
  change deviations p (write p (initial h) (hf.toFinset : Set ℕ)) = _
  rw [dates]
  exact Set.ext fun _ => hf.mem_toFinset

/-- Always take the opposite of what the clerk would do next.
Every finite prefix occurs in the repaired archive. This history never does. -/
theorem unfileable (p : Policy I) (A : Set I) :
    let h := write p A Set.univ
    h ∉ archive p ∧ ∀ k, ∃ g ∈ archive p, g.page k = h.page k := by
  dsimp only
  refine ⟨?_,fun k => every_page p k _⟩
  intro h
  obtain ⟨k,hk⟩ := (eventually_follows p _).mp h
  have e := (appended_iff _ _ _).mpr (hk k le_rfl)
  rw [dates] at e
  exact e (Set.mem_univ k)

end Receipt
#print axioms Receipt.eventually_follows
#print axioms Receipt.extend_page
#print axioms Receipt.every_page
#print axioms Receipt.countable_archive
#print axioms Receipt.unfileable
