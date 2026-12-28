import Clock

/- The second infinite drawer. We use zero-based positions in each block.
There is deliberately no last slot in the first block. -/
namespace LimitDesk
open Receipt Ordinal
variable {I : Type}

open Classical in
/-- The first 1 selects a drawer. An all-zero first block selects drawer 0. -/
noncomputable def address (h : History I) : ℕ :=
  if found : ∃ n, bit h n then Nat.find found else 0

def marker (I : Type) (n : ℕ) : History I := write (zeroRule I) ∅ {n}

theorem marker_bit (n i : ℕ) : bit (marker I n) i ↔ i = n := by
  rw [← actual,marker,dates]
  exact Set.mem_singleton_iff

theorem address_marker (n : ℕ) : address (marker I n) = n := by
  classical
  have yes : ∃ m, bit (marker I n) m := ⟨n,(marker_bit _ _).mpr rfl⟩
  rw [address,dite_eq_left yes]
  exact (marker_bit n _).mp (Nat.find_spec yes)

theorem address_zero : address (follow (zeroRule I) ∅) = 0 := by
  have no : ¬∃ m, bit (follow (zeroRule I) ∅) m := by
    rintro ⟨m,hm⟩
    rw [← actual,clean] at hm
    exact hm
  rw [address,dite_eq_right no]

/-- This is a predicate on the full, unrestricted two-block history. -/
def drawer (x : Double I) : Prop := bit x (address (book x))

theorem drawer_join (h : History I) (s : Set ℕ) :
    drawer (join h s) ↔ address h ∈ s := by
  rw [drawer,book_join,bit_join]

/-- Exactly when the answer is forced, for every input and observation time.
If the selected drawer is unread, changing just that bit defeats the verdict. -/
theorem exact_time (x : Double I) (t : Time) :
    Forced drawer x t ↔ ω + (address (book x) : Time) < t := by
  let n := address (book x)
  constructor
  · intro forced
    by_contra late
    have le : t ≤ ω + (n : Time) := le_of_not_gt late
    let S : Set ℕ := {i | ¬ (i = n ↔ bit x i)}
    let y := join (book x) S
    have fy : book y = book x := book_join _ _
    have same : Same (ω + (n : Time)) x y := by
      refine ⟨by rw [fy],fun _ _ => by rw [fy],?_⟩
      intro i hi
      have lt : i < n := Nat.cast_lt.mp ((add_lt_add_iff_left _).mp hi)
      change bit x i ↔ bit (join (book x) S) i
      rw [bit_join]
      simp [S,lt.ne]
    have clash := forced y (shrink le same)
    change bit x n ↔ drawer (join (book x) S) at clash
    rw [drawer_join] at clash
    change bit x n ↔ ¬(n = n ↔ bit x n) at clash
    exact iff_not_self (by simpa only [eq_self,true_iff] using clash)
  · intro early y same
    have e : book x = book y :=
      (limit_view _ _).mp (shrink (le_trans le_self_add early.le) same)
    rw [drawer,drawer,← e]
    exact same.2.2 _ early

theorem individually (I : Type) : Each (drawer (I := I)) (ω + ω) := by
  intro x
  let n := address (book x)
  refine ⟨ω + ((n+1 : ℕ) : Time), (add_lt_add_iff_left _).mpr
    (Ordinal.natCast_lt_omega0 _), (exact_time _ _).mpr ?_⟩
  exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n))

theorem no_common (I : Type) : ¬ Common (drawer (I := I)) (ω + ω) := by
  rintro ⟨t,ht,forced⟩
  obtain ⟨n,le⟩ := cofinal ht
  have e := (exact_time _ _).mp (forced (join (marker I n) ∅))
  rw [book_join,address_marker] at e
  exact (not_lt.mpr le) e

/-- In the two-block observation schedule, this is the first possible
failure of exchanging a per-input deadline for one common deadline. -/
def Failure (I : Type) (a : Time) : Prop :=
  ∃ q : Question I, Each q a ∧ ¬Common q a

theorem first_failure (I : Type) [Finite I] :
    IsLeast {a : Time | Failure I a} (ω + ω) := by
  refine ⟨⟨drawer,individually I,no_common I⟩,?_⟩
  rintro a ⟨q,hq,bad⟩
  exact le_of_not_gt (fun ha => bad (earlier_clocks q a ha hq))

/-- A summary must be chosen before the second block is disclosed.
The receiver may then use the whole second block. -/
def Works {M : Type} (send : History I → M) (readBack : M → Set ℕ → Prop) : Prop :=
  ∀ h s, readBack (send h) s ↔ drawer (join h s)

theorem natural_suffices (I : Type) :
    Works (@address I) (fun n s => n ∈ s) := fun h s => (drawer_join h s).symm

theorem separates_addresses {M : Type} {send : History I → M}
    {readBack : M → Set ℕ → Prop} (ok : Works send readBack) {h g : History I}
    (e : send h = send g) : address h = address g := by
  have agree : address h ∈ ({address g} : Set ℕ) ↔ address g ∈ ({address g} : Set ℕ) := by
    rw [← drawer_join,← drawer_join,← ok,← ok,e]
  exact Set.mem_singleton_iff.mp (agree.mpr (Set.mem_singleton _))

theorem no_finite_summary {M : Type} [Finite M] (send : History I → M)
    (readBack : M → Set ℕ → Prop) : ¬ Works send readBack := by
  intro ok
  have inj : Function.Injective (fun n => send (marker I n)) := by
    intro i j e
    have h := separates_addresses ok (h := marker I i) (g := marker I j) e
    rwa [address_marker,address_marker] at h
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ) (Finite.of_injective _ inj)

end LimitDesk
#print axioms LimitDesk.address_marker
#print axioms LimitDesk.address_zero
#print axioms LimitDesk.exact_time
#print axioms LimitDesk.individually
#print axioms LimitDesk.no_common
#print axioms LimitDesk.first_failure
#print axioms LimitDesk.natural_suffices
#print axioms LimitDesk.separates_addresses
#print axioms LimitDesk.no_finite_summary
