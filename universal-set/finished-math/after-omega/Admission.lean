import Drawer

/- The clock depends on which histories can visit the office. Any
restriction of the first block that keeps all finite pages but omits
even one path moves the first failure all the way down to ω. -/
namespace LimitDesk
open Receipt FinishedMath Ordinal
variable {I : Type}

def Covers (C : Set (History I)) : Prop :=
  ∀ k (B : Page I k), ∃ h ∈ C, h.page k = B

def Diff (a h : History I) (n : ℕ) : Prop :=
  h.page n ≠ a.page n ∧ ∀ i < n, h.page i = a.page i

def evenPage (a h : History I) : Prop := ∃ n, Diff a h n ∧ n % 2 = 0

theorem first_diff {a h : History I} (ne : h ≠ a) : ∃ n, Diff a h n := by
  classical
  have e : ∃ n, h.page n ≠ a.page n := by
    by_contra! eq
    exact ne (History.ext (funext eq))
  exact ⟨Nat.find e,Nat.find_spec e,fun i lt => by
    by_contra bad
    exact (not_le.mpr lt) (Nat.find_min' e bad)⟩

theorem Diff.verdict {a h : History I} {n : ℕ} (d : Diff a h n) :
    evenPage a h ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨j,hj,hpar⟩
    rcases lt_trichotomy j n with lt|eq|gt
    · exact (hj.1 (d.2 j lt)).elim
    · exact eq ▸ hpar
    · exact (d.1 (hj.2 n gt)).elim
  · exact fun parity => ⟨n,d,parity⟩

/-- An outsider a is a reference string. Every allowed visitor eventually
differs from it, even if we cannot predict when. -/
theorem Diff.forces {a h : History I} {n : ℕ} (d : Diff a h n)
    {y : History I} (e : h.page n = y.page n) : evenPage a h ↔ evenPage a y := by
  have dy : Diff a y n := ⟨fun f => d.1 (e.trans f),
    fun i hi => (earlier hi.le e).symm.trans (d.2 i hi)⟩
  exact d.verdict.trans dy.verdict.symm

/-- Copy a for n steps, then flip its next bit. Finite coverage realizes
that page in the archive, regardless of its later continuation. -/
theorem late_diff {C : Set (History I)} (full : Covers C) (a : History I) (n : ℕ) :
    ∃ h ∈ C, Diff a h (n+1) := by
  obtain ⟨h,mem,e⟩ := full (n+1) (file (fun _ => ¬bit a n) (a.page n))
  have prev : h.page n = a.page n := by rw [← h.coherent n,e,preserved]
  refine ⟨h,mem,?_,fun i hi => earlier (Nat.lt_succ_iff.mp hi) prev⟩
  intro eq
  have opposite : bit h n ↔ ¬bit a n := by rw [bit,e]; exact Iff.rfl
  have same : bit a n ↔ bit h n := by rw [bit,bit,eq]
  exact iff_not_self (same.trans opposite)

def On (C : Set (History I)) (q : Question I) (t : Time) (x : Double I) : Prop :=
  ∀ y, book y ∈ C → Same t x y → (q x ↔ q y)

def EachOn (C : Set (History I)) (q : Question I) (a : Time) : Prop :=
  ∀ x, book x ∈ C → ∃ t < a, On C q t x

def CommonOn (C : Set (History I)) (q : Question I) (a : Time) : Prop :=
  ∃ t < a, ∀ x, book x ∈ C → On C q t x

def Gap (C : Set (History I)) (a : Time) : Prop :=
  ∃ q : Question I, EachOn C q a ∧ ¬ CommonOn C q a

theorem proper_gap {C : Set (History I)} (full : Covers C) {a : History I} (out : a ∉ C) :
    Gap C ω := by
  refine ⟨fun x => evenPage a (book x), ?_, ?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := first_diff (a := a) (h := book x) (fun e => out (e ▸ hx))
    refine ⟨n,Ordinal.natCast_lt_omega0 n,fun y _ same => ?_⟩
    exact hn.forces ((finite_view _ _ _).mp same)
  · rintro ⟨t,lt,all⟩
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp lt
    obtain ⟨h,hh,dh⟩ := late_diff full a n
    obtain ⟨g,hg,dg⟩ := late_diff full a (n+1)
    have e : Same (n : Time) (join h ∅) (join g ∅) := by
      rw [finite_view,book_join,book_join]
      exact (dh.2 n (by omega)).trans (dg.2 n (by omega)).symm
    have same := all (join h ∅) (by rwa [book_join]) (join g ∅) (by rwa [book_join]) e
    change evenPage a (book (join h ∅)) ↔ evenPage a (book (join g ∅)) at same
    rw [book_join,book_join,dh.verdict,dg.verdict] at same
    omega

theorem first_proper_gap {C : Set (History I)} (full : Covers C) (proper : C ≠ Set.univ) :
    IsLeast {a : Time | Gap C a} ω := by
  have omitted : ∃ a, a ∉ C := by
    by_contra! h
    exact proper (Set.eq_univ_of_forall h)
  obtain ⟨_,out⟩ := omitted
  refine ⟨proper_gap full out,?_⟩
  rintro a ⟨q,per,no⟩
  by_contra! lt
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp lt
  cases n with
  | zero =>
    obtain ⟨h,hh,_⟩ := full 0 ∅
    obtain ⟨t,ht,_⟩ := per (join h ∅) (by rwa [book_join])
    rw [Nat.cast_zero] at ht
    exact (not_lt.mpr zero_le) ht
  | succ n =>
    rw [Nat.cast_succ,← Order.succ_eq_add_one] at per no
    apply no
    refine ⟨n,Order.lt_succ _,?_⟩
    intro x hx y hy same
    obtain ⟨t,lt,e⟩ := per x hx
    exact e y hy (shrink (Order.lt_succ_iff.mp lt) same)

theorem gap_univ (a : Time) :
    Gap (Set.univ : Set (History I)) a ↔ Failure I a := by
  simp only [Gap,EachOn,CommonOn,On,Failure,Each,Common,Forced,Set.mem_univ,true_implies]

/-- Identical finite coverage. Two different exact first failure ordinals. -/
theorem admission_changes_clock (I : Type) [Finite I] (p : Policy I) :
    IsLeast {a : Time | Gap (archive p) a} ω ∧
    IsLeast {a : Time | Gap (Set.univ : Set (History I)) a} (ω+ω) := by
  constructor
  · apply first_proper_gap (every_page p)
    intro e
    exact (unfileable p ∅).1 (by rw [e]; exact Set.mem_univ _)
  · simpa only [gap_univ] using first_failure I

end LimitDesk
#print axioms LimitDesk.first_diff
#print axioms LimitDesk.late_diff
#print axioms LimitDesk.proper_gap
#print axioms LimitDesk.first_proper_gap
#print axioms LimitDesk.admission_changes_clock
