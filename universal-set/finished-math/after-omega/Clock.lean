import Deadline

/- Two consecutive blocks of natural-numbered receipts. An observation
at time t contains every position strictly below t. The original subset
is present at time zero. -/
namespace LimitDesk
open Receipt Ordinal
variable {I : Type}

abbrev Time := Ordinal.{0}
abbrev Double (I : Type) := History (Items I)
abbrev Question (I : Type) := Double I → Prop

theorem clock_type :
    Ordinal.type (Sum.Lex (α := ℕ) (β := ℕ) (· < ·) (· < ·)) = ω + ω := by
  rw [Ordinal.type_sum_lex,Ordinal.type_nat_lt]

def book (x : Double I) : History I := (atOmega I).symm (initial x)

/-- Combine any first history and any second block. -/
def join (h : History I) (bits : Set ℕ) : Double I :=
  write (zeroRule (Items I)) (atOmega I h) bits

theorem book_join (h : History I) (bits : Set ℕ) : book (join h bits) = h := by
  rw [book,join,start,Equiv.symm_apply_apply]

theorem bit_join (h : History I) (bits : Set ℕ) (i : ℕ) :
    bit (join h bits) i ↔ i ∈ bits := by
  rw [← actual,join,dates]

def Same (t : Time) (x y : Double I) : Prop :=
  initial (book x) = initial (book y) ∧
  (∀ i : ℕ, (i : Time) < t → (bit (book x) i ↔ bit (book y) i)) ∧
  (∀ j : ℕ, ω + (j : Time) < t → (bit x j ↔ bit y j))

theorem shrink {a b : Time} (le : a ≤ b) {x y : Double I} (e : Same b x y) :
    Same a x y :=
  ⟨e.1,fun i hi => e.2.1 i (lt_of_lt_of_le hi le),fun j hj => e.2.2 j (lt_of_lt_of_le hj le)⟩

theorem page_bits (x y : History I) (n : ℕ) :
    x.page n = y.page n ↔
      initial x = initial y ∧ ∀ i < n, (bit x i ↔ bit y i) := by
  rw [prefix_iff (zeroRule I)]
  simp only [actual]

theorem finite_view (n : ℕ) (x y : Double I) :
    Same (n : Time) x y ↔ (book x).page n = (book y).page n := by
  rw [page_bits]
  constructor
  · exact fun e => ⟨e.1,fun i hi => e.2.1 i (Nat.cast_lt.mpr hi)⟩
  · rintro ⟨h,e⟩
    refine ⟨h,fun i hi => e i (Nat.cast_lt.mp hi),?_⟩
    intro j hj
    exact ((not_lt.mpr (le_self_add : (ω : Time) ≤ ω + j))
      (lt_trans hj (Ordinal.natCast_lt_omega0 _))).elim

theorem all_bits (x y : History I) :
    x = y ↔ initial x = initial y ∧ ∀ i, (bit x i ↔ bit y i) := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨a,b⟩
    apply History.ext
    funext n
    exact (page_bits _ _ _).mpr ⟨a,fun i _ => b i⟩

/-- A stage after the first limit can see the entire first block. -/
theorem second_view (n : ℕ) (x y : Double I) :
    Same (ω + (n : Time)) x y ↔ x.page n = y.page n := by
  rw [page_bits]
  constructor
  · intro h
    have eq : book x = book y := (all_bits _ _).mpr ⟨h.1,
      fun i => h.2.1 i (lt_of_lt_of_le (Ordinal.natCast_lt_omega0 i) le_self_add)⟩
    exact ⟨(atOmega I).symm.injective eq,fun i hi =>
      h.2.2 i ((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hi))⟩
  · rintro ⟨e,f⟩
    have b : book x = book y := congrArg (atOmega I).symm e
    exact ⟨congrArg initial b,fun _ _ => by rw [b],
      fun j hj => f j (Nat.cast_lt.mp ((add_lt_add_iff_left _).mp hj))⟩

theorem limit_view (x y : Double I) : Same ω x y ↔ book x = book y := by
  have e := second_view 0 x y
  rw [Nat.cast_zero,add_zero] at e
  exact e.trans (Equiv.apply_eq_iff_eq (atOmega I).symm).symm

def Forced (q : Question I) (x : Double I) (t : Time) : Prop :=
  ∀ y, Same t x y → (q x ↔ q y)

def Each (q : Question I) (a : Time) : Prop :=
  ∀ x, ∃ t < a, Forced q x t

def Common (q : Question I) (a : Time) : Prop :=
  ∃ t < a, ∀ x, Forced q x t

theorem first_deadline [Finite I] (q : Question I) (h : Each q ω) : Common q ω := by
  let r : Stamp I := fun x => q (join x ∅)
  have atN (x : Double I) : ∃ n : ℕ, Forced q x n := by
    obtain ⟨t,ht,e⟩ := h x
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ht
    exact ⟨n,e⟩
  have hr : Settles r := by
    intro x
    obtain ⟨n,e⟩ := atN (join x ∅)
    refine ⟨n,fun y hy => e (join y ∅) ?_⟩
    rw [finite_view,book_join,book_join]
    exact hy
  have strip (x : Double I) : q x ↔ r (book x) := by
    obtain ⟨n,e⟩ := atN x
    apply e
    rw [finite_view,book_join]
  obtain ⟨n,hn⟩ := (deadline r).mp hr
  exact ⟨n,Ordinal.natCast_lt_omega0 n, fun x y same =>
    (strip x).trans ((hn _ _ ((finite_view n x y).mp same)).trans (strip y).symm)⟩

theorem cofinal {a : Time} (ha : a < ω + ω) : ∃ n : ℕ, a ≤ ω + (n : Time) := by
  obtain ⟨b,hb,e⟩ := (Ordinal.lt_add_iff Ordinal.omega0_ne_zero).mp ha
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hb
  exact ⟨n,e⟩

theorem before_two {a : Time} (ha : a < ω + ω) :
    a = 0 ∨ a = ω ∨ ∃ b : Time, a = Order.succ b := by
  obtain ⟨n,en⟩ := cofinal ha
  clear ha
  induction n with
  | zero =>
    rw [Nat.cast_zero,add_zero] at en
    rcases en.eq_or_lt with e|lt
    · exact .inr (.inl e)
    obtain ⟨j,rfl⟩ := Ordinal.lt_omega0.mp lt
    cases j with
    | zero => exact .inl Nat.cast_zero
    | succ j => exact .inr (.inr ⟨j,by rw [Nat.cast_succ,Order.succ_eq_add_one]⟩)
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one] at en
    rcases en.eq_or_lt with e|lt
    · exact .inr (.inr ⟨_,e⟩)
    · exact ih (Order.lt_succ_iff.mp lt)

/-- Any deadline strictly earlier than two whole blocks has this property. -/
theorem earlier_clocks [Finite I] (q : Question I) (a : Time) (ha : a < ω + ω)
    (h : Each q a) : Common q a := by
  rcases before_two ha with rfl|rfl|⟨b,rfl⟩
  · obtain ⟨_,lt,_⟩ := h (join (follow (zeroRule I) ∅) ∅)
    exact ((not_lt.mpr zero_le) lt).elim
  · exact first_deadline q h
  · refine ⟨b,Order.lt_succ b,?_⟩
    intro x y same
    obtain ⟨t,lt,e⟩ := h x
    exact e y (shrink (Order.lt_succ_iff.mp lt) same)

end LimitDesk
#print axioms LimitDesk.clock_type
#print axioms LimitDesk.finite_view
#print axioms LimitDesk.second_view
#print axioms LimitDesk.limit_view
#print axioms LimitDesk.first_deadline
#print axioms LimitDesk.earlier_clocks
