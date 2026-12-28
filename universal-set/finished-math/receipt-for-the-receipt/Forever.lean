import Archive

namespace Receipt
open Cardinal
variable {I : Type}

/-- Keep the first k decisions. Use alternate new dates for a diagonal
against the list and leave all the other new dates free. -/
def avoid (k : ℕ) (past : Set ℕ) (L : ℕ → Set ℕ) (free : Set ℕ) : Set ℕ :=
  {i | if i < k then i ∈ past
       else if (i-k)%2 = 0 then i ∉ L ((i-k)/2) else (i-k)/2 ∈ free}

theorem avoid_past (k : ℕ) (past : Set ℕ) (L : ℕ → Set ℕ) (free : Set ℕ) :
    ∀ i < k, (i ∈ avoid k past L free ↔ i ∈ past) := by
  intro i hi
  simp [avoid,hi]

theorem avoid_row (k : ℕ) (past : Set ℕ) (L : ℕ → Set ℕ) (free : Set ℕ) (j : ℕ) :
    avoid k past L free ≠ L j := by
  let i := k+2*j
  have ge : ¬ i < k := by unfold i; omega
  have even : (i-k)%2 = 0 := by unfold i; omega
  have div : (i-k)/2 = j := by unfold i; omega
  have e : i ∈ avoid k past L free ↔ i ∉ L j := by simp [avoid,ge,even,div]
  intro h
  rw [h] at e
  exact iff_not_self e

theorem free_bits (k : ℕ) (past : Set ℕ) (L : ℕ → Set ℕ) :
    Function.Injective (avoid k past L) := by
  intro S T e
  ext j
  let i := k+2*j+1
  have ge : ¬ i < k := by unfold i; omega
  have odd : (i-k)%2 ≠ 0 := by unfold i; omega
  have div : (i-k)/2 = j := by unfold i; omega
  have h : i ∈ avoid k past L S ↔ i ∈ avoid k past L T := by rw [e]
  simpa [avoid,ge,odd,div] using h

/-- After any specified finite page, deleting any countable collection
of complete histories still leaves exactly continuum many continuations.
Even the original set of objects need not be finite here. -/
theorem beyond_any_list (k : ℕ) (B : Page I k) (C : Set (History I)) (hc : C.Countable) :
    Cardinal.mk {h : History I // h.page k = B ∧ h ∉ C} = Cardinal.continuum := by
  let p : Policy I := fun _ _ => False
  obtain ⟨g,hg,_⟩ := extend_page p k B
  let nonempty : Nonempty (History I) := ⟨g⟩
  obtain ⟨list,listed⟩ := Set.countable_iff_exists_subset_range.mp hc
  let L := fun i => deviations p (list i)
  let family := fun S => write p (initial g) (avoid k (deviations p g) L S)
  have bits (S : Set ℕ) : deviations p (family S) = avoid k (deviations p g) L S := dates _ _ _
  have past (S : Set ℕ) : (family S).page k = B := by
    apply Eq.trans _ hg
    apply (prefix_iff p _ _ k).mpr
    rw [bits]
    exact ⟨rfl,avoid_past _ _ _ _⟩
  have out (S : Set ℕ) : family S ∉ C := by
    intro inside
    obtain ⟨j,e⟩ := listed inside
    exact avoid_row k (deviations p g) L S j
      ((bits S).symm.trans (congrArg (deviations p) e.symm))
  let lower : Set ℕ → {h : History I // h.page k = B ∧ h ∉ C} :=
    fun S => ⟨family S,past S,out S⟩
  have inj : Function.Injective lower := by
    intro S T e
    have a : family S = family T := congrArg Subtype.val e
    apply free_bits k (deviations p g) L
    rw [← bits S,← bits T,a]
  let upper : {h : History I // h.page k = B ∧ h ∉ C} → Set ℕ :=
    fun h => deviations p h.val
  have inj' : Function.Injective upper := by
    intro x y e
    apply Subtype.ext
    exact unique p _ _ (((prefix_iff p x.val y.val k).mp
      (x.property.1.trans y.property.1.symm)).1) e
  have size : Cardinal.mk (Set ℕ) = Cardinal.continuum := by
    rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  rw [← size]
  exact le_antisymm (Cardinal.mk_le_of_injective inj') (Cardinal.mk_le_of_injective inj)

/-- The same archive passes every finite request and still has the
maximum possible number of omissions inside every such request. -/
theorem department [Finite I] (p : Policy I) :
    (archive p).Countable ∧ ∀ (k : ℕ) (B : Page I k),
      (∃ h ∈ archive p, h.page k = B) ∧
        Cardinal.mk {h : History I // h.page k = B ∧ h ∉ archive p} = Cardinal.continuum :=
  ⟨countable_archive p, fun k B =>
    ⟨every_page p k B, beyond_any_list k B _ (countable_archive p)⟩⟩

end Receipt
#print axioms Receipt.avoid_row
#print axioms Receipt.free_bits
#print axioms Receipt.beyond_any_list
#print axioms Receipt.department
