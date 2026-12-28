import FirstLimit

/- When does a limit stamp actually depend on only a finite page?
A total rule can have a different stopping time on every input. -/
namespace LimitDesk
open Receipt
variable {I : Type}

/-- Every history has some finite page after which the answer is forced. -/
def Settles (q : Stamp I) : Prop :=
  ∀ x, ∃ n : ℕ, ∀ y : History I, x.page n = y.page n → (q x ↔ q y)

/-- One deadline works for all inputs at once. -/
def Bound (q : Stamp I) (n : ℕ) : Prop :=
  ∀ x y, x.page n = y.page n → (q x ↔ q y)

theorem earlier {m n : ℕ} (le : m ≤ n) {x y : History I} (e : x.page n = y.page n) :
    x.page m = y.page m := by
  obtain ⟨a,d⟩ := (prefix_iff (zeroRule I) x y n).mp e
  exact (prefix_iff (zeroRule I) x y m).mpr ⟨a,fun i hi => d i (lt_of_lt_of_le hi le)⟩

/-- Binary coordinates with their product topology. -/
abbrev Tape (I : Type) := Items I → Bool

def readTape (b : Tape I) : History I :=
  write (zeroRule I) {i | b (.inl i) = true} {i | b (.inr i) = true}

theorem onto (I : Type) : Function.Surjective (@readTape I) := by
  classical
  intro x
  let b : Tape I := Sum.elim (fun i => decide (i ∈ initial x))
    (fun i => decide (i ∈ deviations (zeroRule I) x))
  refine ⟨b,unique (zeroRule I) _ x ?_ ?_⟩
  · rw [readTape, start]
    ext i
    simp [b]
  · rw [readTape, dates]
    ext i
    simp [b]

/-- A finite page fixes the old items and the first n receipt bits. -/
theorem page_open [Finite I] (x : History I) (n : ℕ) :
    IsOpen {b : Tape I | (readTape b).page n = x.page n} := by
  let left := fun i : I => {b : Tape I | b (.inl i) = true ↔ i ∈ initial x}
  let right := fun i : Fin n =>
    {b : Tape I | b (.inr i.val) = true ↔ i.val ∈ deviations (zeroRule I) x}
  have e : {b : Tape I | (readTape b).page n = x.page n} =
      (⋂ i, left i) ∩ (⋂ i, right i) := by
    ext b
    simp only [Set.mem_ofPred_eq, prefix_iff (zeroRule I), readTape, start, dates,
      Set.mem_inter_iff, Set.mem_iInter, left, right]
    exact and_congr Set.ext_iff (by
      constructor
      · intro h i
        exact h i.val i.isLt
      · intro h i hi
        exact h ⟨i,hi⟩)
  rw [e]
  refine IsOpen.inter (isOpen_iInter_of_finite ?_) (isOpen_iInter_of_finite ?_)
  · intro i
    exact (isOpen_discrete {v : Bool | v = true ↔ i ∈ initial x}).preimage
      (continuous_apply (A := fun _ : Items I => Bool) (Sum.inl i))
  · intro i
    exact (isOpen_discrete {v : Bool | v = true ↔ i.val ∈ deviations (zeroRule I) x}).preimage
      (continuous_apply (A := fun _ : Items I => Bool) (Sum.inr i.val))

/-- Compactness converts pointwise finite determination into a uniform bound.
No algorithm, efficiency bound or continuity of the filing policy is assumed. -/
theorem deadline [Finite I] (q : Stamp I) : Settles q ↔ ∃ n, Bound q n := by
  classical
  constructor
  · intro localStop
    choose k hk using localStop
    let U (x : History I) := {b : Tape I | (readTape b).page (k x) = x.page (k x)}
    have cover : (Set.univ : Set (Tape I)) ⊆ ⋃ x, U x := by
      intro b _
      exact Set.mem_iUnion.mpr ⟨readTape b,rfl⟩
    obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun x => page_open x (k x)) cover
    refine ⟨s.sup k,?_⟩
    intro x y e
    obtain ⟨b,rfl⟩ := onto I x
    obtain ⟨a,ha,hb⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ b))
    have ex : a.page (k a) = (readTape b).page (k a) := Eq.symm hb
    have ey : a.page (k a) = y.page (k a) :=
      ex.trans (earlier (Finset.le_sup (f := k) ha) e)
    exact (hk a _ ex).symm.trans (hk a _ ey)
  · rintro ⟨n,hn⟩ x
    exact ⟨n,hn x⟩

/-- All permanent files suffice as tests for two rules that settle on
every possible history. No finite test suite is asserted here. -/
theorem agreement (p : Policy I) (q r : Stamp I) (hq : Settles q) (hr : Settles r)
    (tested : ∀ h ∈ archive p, q h ↔ r h) : q = r := by
  funext x
  obtain ⟨n,hn⟩ := hq x
  obtain ⟨m,hm⟩ := hr x
  obtain ⟨y,hy,ey⟩ := every_page p (max n m) (x.page (max n m))
  exact propext ((hn y (earlier (le_max_left _ _) ey.symm)).trans
    ((tested _ hy).trans (hm y (earlier (le_max_right _ _) ey.symm)).symm))

/-- Every finite observation admits both answers for the inherited-file seal. -/
theorem never_forced [Finite I] (p : Policy I) (x : History I) (n : ℕ) :
    ∃ y, x.page n = y.page n ∧ ¬ (inherited p x ↔ inherited p y) := by
  obtain ⟨a,b,ea,eb,ha,hb⟩ := collision p n (x.page n)
  by_cases hx : inherited p x
  · exact ⟨b,eb.symm,fun h => hb (h.mp hx)⟩
  · exact ⟨a,ea.symm,fun h => hx (h.mpr ha)⟩

theorem inherited_not_finite [Finite I] (p : Policy I) : ¬ Settles (inherited p) := by
  intro h
  let x := follow p ∅
  obtain ⟨n,hn⟩ := h x
  obtain ⟨y,hy,bad⟩ := never_forced p x n
  exact bad (hn y hy)

/-- Two rules can agree on every permanent file and disagree elsewhere. -/
theorem audit_trap (p : Policy I) :
    (∀ h ∈ archive p, inherited p h ↔ True) ∧ inherited p ≠ (fun _ => True) := by
  refine ⟨fun h hh => iff_true_intro hh,?_⟩
  intro eq
  have outside := (unfileable p ∅).1
  apply outside
  change inherited p (write p ∅ Set.univ)
  rw [eq]
  trivial

end LimitDesk
#print axioms LimitDesk.onto
#print axioms LimitDesk.page_open
#print axioms LimitDesk.deadline
#print axioms LimitDesk.agreement
#print axioms LimitDesk.never_forced
#print axioms LimitDesk.inherited_not_finite
#print axioms LimitDesk.audit_trap
