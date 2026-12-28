import Pending

/- Form 17ω. An old item or a natural-numbered receipt. We reuse the
actual histories and filing operation from the two preceding studies. -/
namespace LimitDesk
open Receipt FinishedMath Cardinal
variable {I : Type}

abbrev Items (I : Type) := I ⊕ ℕ
abbrev Stamp (I : Type) := History I → Prop

def zeroRule (I : Type) : Policy I := fun _ _ => False

theorem actual (x : History I) (n : ℕ) :
    n ∈ deviations (zeroRule I) x ↔ bit x n := by
  classical
  change (¬(bit x n ↔ False)) ↔ _
  simp

/-- A complete coherent history is exactly the page at the first limit. -/
def atOmega (I : Type) : History I ≃ Set (Items I) :=
  (coordinates (zeroRule I)).trans Set.sumEquiv.symm.toEquiv

theorem first (x : History I) (i : I) :
    Sum.inl i ∈ atOmega I x ↔ i ∈ initial x := by
  simp [atOmega, coordinates]

theorem receipt (x : History I) (n : ℕ) :
    Sum.inr n ∈ atOmega I x ↔ bit x n := by
  simpa [atOmega, coordinates] using actual x n

theorem omega_size [Finite I] : #(History I) = continuum := by
  rw [mk_congr (atOmega I),mk_set,mk_eq_aleph0 (Items I),two_power_aleph0]

/-- One new bit per admitted limit page. No assumption of computability. -/
def issue (q : Stamp I) (x : History I) : Set (Option (Items I)) :=
  file (fun B => q ((atOmega I).symm B)) (atOmega I x)

theorem back (q : Stamp I) (x : History I) :
    old (issue q x) = atOmega I x := preserved _ _

theorem new_bit (q : Stamp I) (x : History I) :
    none ∈ issue q x ↔ q x := by
  change q ((atOmega I).symm (atOmega I x)) ↔ q x
  rw [Equiv.symm_apply_apply]

theorem unique_old (q : Stamp I) : Function.Injective (issue q) := by
  intro x y same
  apply (atOmega I).injective
  rw [← back q,← back q y,same]

def issued (q : Stamp I) (C : Set (History I)) : Set (Set (Option (Items I))) :=
  Set.range (fun h : C => issue q h.val)

theorem kept (q : Stamp I) (C : Set (History I)) :
    #(issued q C) = #C := by
  have inj : Function.Injective (fun h : C => issue q h.val) :=
    fun _ _ e => Subtype.ext (unique_old q e)
  exact (mk_congr (Equiv.ofInjective _ inj)).symm

/-- For an admitted history exactly one of its two children is filed. -/
theorem successor_test (q : Stamp I) (C : Set (History I)) (x : History I) (b : Prop) :
    file (fun _ => b) (atOmega I x) ∈ issued q C ↔ x ∈ C ∧ (b ↔ q x) := by
  constructor
  · rintro ⟨⟨y,hy⟩,e⟩
    change issue q y = file _ _ at e
    have same : y = x := (atOmega I).injective <| by
      rw [← back q y,e,preserved]
    subst y
    refine ⟨hy,?_⟩
    have bitEq := new_bit q x
    rw [e] at bitEq
    exact bitEq
  · rintro ⟨hx,hb⟩
    refine ⟨⟨x,hx⟩,?_⟩
    change issue q x = _
    ext (_|i)
    · exact (new_bit q x).trans hb.symm
    · exact Iff.rfl

/-- Even if all paths are admitted, the opposite child is missing for
each path. A continuum of omissions survives every admission policy. -/
theorem lost [Finite I] (q : Stamp I) (C : Set (History I)) :
    #{B : Set (Option (Items I)) // B ∉ issued q C} = continuum := by
  let other (x : History I) := file (fun _ => ¬q x) (atOmega I x)
  have absent (x : History I) : other x ∉ issued q C := by
    intro h
    exact iff_not_self ((successor_test q C x (¬q x)).mp h).2.symm
  let f : History I → {B : Set (Option (Items I)) // B ∉ issued q C} :=
    fun x => ⟨other x,absent x⟩
  have inj : Function.Injective f := by
    intro x y h
    have e : other x = other y := congrArg Subtype.val h
    apply (atOmega I).injective
    exact congrArg (@old (Items I)) e
  have lower := mk_le_of_injective inj
  rw [omega_size] at lower
  refine le_antisymm ((mk_subtype_le _).trans ?_) lower
  rw [mk_set,mk_eq_aleph0 (Option (Items I)),two_power_aleph0]

theorem permanent_size [Finite I] (p : Policy I) : #(archive p) = ℵ₀ := by
  have upper := mk_le_aleph0_iff.mpr (countable_archive p).to_subtype
  have low := mk_subtype_mono (p := fun h : History I => h.page 0 = ∅ ∧ h ∈ archive p)
    (q := fun h => h ∈ archive p) (fun _ h => h.2)
  rw [inside p 0 ∅] at low
  exact le_antisymm upper low

theorem first_successor [Finite I] (p : Policy I) (q : Stamp I) :
    #(issued q (archive p)) = ℵ₀ ∧
    #(issued q Set.univ) = continuum ∧
    #{B : Set (Option (Items I)) // B ∉ issued q Set.univ} = continuum := by
  rw [kept,kept,permanent_size,mk_univ,omega_size]
  exact ⟨rfl,rfl,lost _ _⟩

/-- Proposed seal for all admitted paths. This reads the entire ω-history. -/
def inherited (p : Policy I) : Stamp I := fun h => h ∈ archive p

theorem seal_exact (p : Policy I) (h : History I) :
    none ∈ issue (inherited p) h ↔ h ∈ archive p := new_bit _ _

end LimitDesk
#print axioms LimitDesk.atOmega
#print axioms LimitDesk.first
#print axioms LimitDesk.receipt
#print axioms LimitDesk.omega_size
#print axioms LimitDesk.successor_test
#print axioms LimitDesk.kept
#print axioms LimitDesk.lost
#print axioms LimitDesk.first_successor
#print axioms LimitDesk.seal_exact
