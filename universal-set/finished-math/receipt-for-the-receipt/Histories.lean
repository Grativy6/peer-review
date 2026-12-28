import Rounds

namespace Receipt
open FinishedMath
variable {I : Type}

/-- One actual history. Removing the newest column must recover the previous
page, so no clerk can go back and change an earlier answer. -/
@[ext] structure History (I : Type) where
  page : (k : ℕ) → Page I k
  coherent : ∀ k, old (page (k+1)) = page k

def initial (h : History I) : Set I := h.page 0

def bit (h : History I) (i : ℕ) : Prop :=
  (none : Option (Domain I i)) ∈ h.page (i+1)

/-- Times when the actual receipt bit goes against the policy on this page. -/
def deviations (p : Policy I) (h : History I) : Set ℕ :=
  {i | ¬(bit h i ↔ p i (h.page i))}

def follow (p : Policy I) (A : Set I) : History I where
  page := keep p A
  coherent k := by rw [keep, preserved]

/-- S can be any set of dates, finite or infinite. -/
def write (p : Policy I) (A : Set I) (S : Set ℕ) : History I :=
  follow (fun i B => ¬(i ∈ S ↔ p i B)) A

theorem start (p : Policy I) (A : Set I) (S : Set ℕ) :
    initial (write p A S) = A := rfl

theorem clean (p : Policy I) (A : Set I) :
    deviations p (follow p A) = ∅ := by
  ext i
  change ¬ (bit (follow p A) i ↔ p i (keep p A i)) ↔ False
  have e : bit (follow p A) i ↔ p i (keep p A i) := Iff.rfl
  exact iff_of_false (fun h => h e) id

theorem dates (p : Policy I) (A : Set I) (S : Set ℕ) :
    deviations p (write p A S) = S := by
  ext i
  let Q := p i ((write p A S).page i)
  change (¬ ((¬(i ∈ S ↔ Q)) ↔ Q)) ↔ i ∈ S
  tauto

theorem step (p : Policy I) (x y : History I) (i : ℕ) :
    x.page (i+1) = y.page (i+1) ↔
    x.page i = y.page i ∧ (i ∈ deviations p x ↔ i ∈ deviations p y) := by
  constructor
  · intro e
    have prev : x.page i = y.page i := by rw [← x.coherent i, ← y.coherent i, e]
    refine ⟨prev, ?_⟩
    change (¬ (bit x i ↔ p i (x.page i))) ↔ (¬ (bit y i ↔ p i (y.page i)))
    rw [bit, bit, e, prev]
  · rintro ⟨prev,h⟩
    change (¬ (bit x i ↔ p i (x.page i))) ↔ (¬ (bit y i ↔ p i (y.page i))) at h
    rw [prev] at h
    apply Set.ext
    change ∀ a : Option (Domain I i), a ∈ x.page (i+1) ↔ a ∈ y.page (i+1)
    rintro (_ | a)
    · change bit x i ↔ bit y i
      tauto
    · change a ∈ old (x.page (i+1)) ↔ a ∈ old (y.page (i+1))
      rw [x.coherent, y.coherent, prev]

/-- Sharing the page at k means sharing the entire past through k. -/
theorem prefix_iff (p : Policy I) (x y : History I) (k : ℕ) :
    x.page k = y.page k ↔
    initial x = initial y ∧ ∀ i < k, (i ∈ deviations p x ↔ i ∈ deviations p y) := by
  induction k with
  | zero => exact ⟨fun e => ⟨e,fun _ h => (Nat.not_lt_zero _ h).elim⟩,fun h => h.1⟩
  | succ k ih =>
    rw [step p, ih]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨a,fun i hi => ?_⟩
      by_cases e : i = k
      · exact e ▸ c
      · exact b i (by omega)
    · rintro ⟨a,b⟩
      exact ⟨⟨a,fun i hi => b i (by omega)⟩, b k (by omega)⟩

theorem unique (p : Policy I) (x y : History I)
    (h : initial x = initial y) (d : deviations p x = deviations p y) : x = y := by
  apply History.ext
  funext k
  exact (prefix_iff p x y k).mpr ⟨h,fun _ _ => by rw [d]⟩

/-- The whole infinite object is exactly an original subset and a set of
deviation dates. There is no convergence or probability assumption. -/
def coordinates (p : Policy I) : History I ≃ Set I × Set ℕ where
  toFun h := (initial h, deviations p h)
  invFun pair := write p pair.1 pair.2
  left_inv h := unique p _ h rfl (dates _ _ _)
  right_inv _ := Prod.ext rfl (dates _ _ _)

/-- With no extra pages, passing at every separate finite round is equivalent
to following the same original row for the whole history. -/
theorem fixed_forever (p : Policy I) (h : History I) :
    (∀ k, h.page k ∈ Set.range (office p k)) ↔ h = follow p (initial h) := by
  constructor
  · intro all
    apply History.ext
    funext k
    obtain ⟨A,hA⟩ := all k
    have root : A = initial h := ((prefix_iff p (follow p A) h k).mp hA).1
    rw [← root]
    exact hA.symm
  · intro e k
    exact ⟨initial h, congrArg (fun t => t.page k) e.symm⟩

theorem appended_iff (p : Policy I) (h : History I) (i : ℕ) :
    i ∉ deviations p h ↔ h.page (i+1) = file (p i) (h.page i) := by
  change ¬¬(bit h i ↔ p i (h.page i)) ↔ _
  rw [not_not]
  constructor
  · intro e
    apply Set.ext
    change ∀ a : Option (Domain I i), a ∈ h.page (i+1) ↔ a ∈ file (p i) (h.page i)
    rintro (_ | a)
    · exact e
    · change a ∈ old (h.page (i+1)) ↔ a ∈ h.page i
      rw [h.coherent]
  · intro e
    rw [bit,e]
    exact Iff.rfl

end Receipt
#print axioms Receipt.coordinates
#print axioms Receipt.prefix_iff
#print axioms Receipt.fixed_forever
#print axioms Receipt.appended_iff
