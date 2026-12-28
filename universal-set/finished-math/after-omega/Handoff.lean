import Drawer

/- The two clerks. A summary of the first block is sealed before the
second block is known. The second clerk may inspect the entire second block.
The message is mathematical data. No computability premise is implicit. -/
namespace LimitDesk
open Receipt Ordinal Cardinal
variable {I : Type}

def tailBits (x : Double I) := deviations (zeroRule (Items I)) x

theorem rebuild (x : Double I) : join (book x) (tailBits x) = x := by
  apply unique (zeroRule (Items I))
  · rw [join,start,book,Equiv.apply_symm_apply]
  · exact dates _ _ _

def Match (n : ℕ) (s t : Set ℕ) := ∀ i < n, (i ∈ s ↔ i ∈ t)

theorem join_view (n : ℕ) (h : History I) (s t : Set ℕ) :
    Same (ω + (n : Time)) (join h s) (join h t) ↔ Match n s t := by
  rw [second_view,prefix_iff (zeroRule (Items I))]
  simp only [join,start,dates,true_and,Match]

/-- The full response table after the first clerk has seen h. -/
def response (q : Question I) (h : History I) : Set (Set ℕ) :=
  {s | q (join h s)}

def tables (q : Question I) := Set.range (response q)

def Uses (R : Set (Set ℕ)) (n : ℕ) : Prop :=
  ∀ s t, Match n s t → (s ∈ R ↔ t ∈ R)

def Handoff {M : Type} (q : Question I) (send : History I → M)
    (readBack : M → Set ℕ → Prop) : Prop :=
  ∀ h s, readBack (send h) s ↔ q (join h s)

def Small (q : Question I) : Prop :=
  ∃ M : Type, Finite M ∧ ∃ send : History I → M, ∃ readBack, Handoff q send readBack

/-- Exact information criterion, without any stopping-time assumption. -/
theorem small_iff (q : Question I) : Small q ↔ (tables q).Finite := by
  constructor
  · rintro ⟨M,finite,send,readBack,ok⟩
    apply (Set.finite_range (fun m => {s | readBack m s})).subset
    rintro _ ⟨h,rfl⟩
    exact ⟨send h, Set.ext fun s => ok h s⟩
  · intro finite
    exact ⟨↥(tables q),finite.to_subtype,fun h => ⟨response q h,⟨h,rfl⟩⟩,
      fun m s => s ∈ m.val, fun _ _ => Iff.rfl⟩

/-- Fix the first history. Compactness of the remaining binary block
now gives one finite deadline for this response table. -/
theorem each_table (q : Question I) (eq : Each q (ω+ω)) (R : Set (Set ℕ))
    (mem : R ∈ tables q) : ∃ n, Uses R n := by
  obtain ⟨h,rfl⟩ := mem
  let z := zeroRule Empty
  let r : Stamp Empty := fun x => q (join h (deviations z x))
  have stop : Settles r := by
    intro x
    obtain ⟨a,lt,ok⟩ := eq (join h (deviations z x))
    obtain ⟨n,le⟩ := cofinal lt
    refine ⟨n,fun y e => ok _ (shrink le ?_)⟩
    apply (join_view _ _ _ _).mpr
    exact ((prefix_iff z x y n).mp e).2
  obtain ⟨n,limit⟩ := (deadline r).mp stop
  refine ⟨n,?_⟩
  intro s t agree
  have e : (write z ∅ s).page n = (write z ∅ t).page n := by
    rw [prefix_iff z,dates,dates]
    exact ⟨rfl,agree⟩
  have reply := limit _ _ e
  change q (join h (deviations z (write z ∅ s))) ↔
    q (join h (deviations z (write z ∅ t))) at reply
  rw [dates,dates] at reply
  exact reply

/-- A common length n allows a finite message: the truth table on
the 2^n possible prefixes of the second block. -/
def inflate (n : ℕ) (t : Set (Set (Fin n))) : Set (Set ℕ) :=
  {s | (Fin.val ⁻¹' s : Set (Fin n)) ∈ t}

theorem table_range {R : Set (Set ℕ)} {n : ℕ} (u : Uses R n) :
    R ∈ Set.range (inflate n) := by
  refine ⟨{w | (Fin.val '' w : Set ℕ) ∈ R},?_⟩
  ext s
  change Fin.val '' (Fin.val ⁻¹' s : Set (Fin n)) ∈ R ↔ s ∈ R
  apply u
  intro i hi
  exact ⟨fun ⟨_,hx,e⟩ => e ▸ hx,fun h => ⟨⟨i,hi⟩,h,rfl⟩⟩

theorem countable_tables (q : Question I) (eq : Each q (ω+ω)) :
    (tables q).Countable := by
  classical
  have cover : (⋃ n, Set.range (inflate n)).Countable :=
    Set.countable_iUnion fun n => Set.countable_range _
  apply cover.mono
  intro R mem
  obtain ⟨n,u⟩ := each_table q eq R mem
  exact Set.mem_iUnion.mpr ⟨n,table_range u⟩

theorem common_implies_small (q : Question I) (uniform : Common q (ω+ω)) :
    Small q := by
  classical
  obtain ⟨t,lt,ok⟩ := uniform
  obtain ⟨n,le⟩ := cofinal lt
  apply (small_iff q).mpr
  apply (Set.finite_range (inflate n)).subset
  rintro _ ⟨h,rfl⟩
  exact table_range (fun s t same =>
    ok (join h s) (join h t) (shrink le ((join_view _ _ _ _).mpr same)))

/-- In the class of questions determined on every input strictly before
ω+ω, a single earlier deadline exists exactly when a finite message
can replace the entire first block. -/
theorem handoff_iff (q : Question I) (eq : Each q (ω+ω)) :
    Common q (ω+ω) ↔ Small q := by
  classical
  refine ⟨common_implies_small q,?_⟩
  intro small
  have fin := (small_iff q).mp small
  let R := ↥(tables q)
  let inst : Finite R := fin.to_subtype
  have bounds (r : R) : ∃ n, Uses r.val n := each_table q eq _ r.property
  choose length valid using bounds
  obtain ⟨N,bound⟩ := (Set.finite_range length).bddAbove
  refine ⟨ω + (N : Time),(add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _),?_⟩
  intro x y same
  have firstEq : book x = book y := (limit_view x y).mp (shrink le_self_add same)
  let row : R := ⟨response q (book x),⟨_,rfl⟩⟩
  have le : length row ≤ N := bound ⟨row,rfl⟩
  have tail : Match N (tailBits x) (tailBits y) :=
    ((prefix_iff (zeroRule (Items I)) x y N).mp ((second_view N x y).mp same)).2
  have e := valid row (tailBits x) (tailBits y) (fun i hi => tail i (lt_of_lt_of_le hi le))
  change q (join (book x) (tailBits x)) ↔ q (join (book x) (tailBits y)) at e
  rw [rebuild,firstEq,rebuild] at e
  exact e

/-- Any failure at the second limit has exactly countably many distinct
responses. There is no intermediate case. -/
theorem exact_handoff (q : Question I) (eq : Each q (ω+ω)) (bad : ¬ Common q (ω+ω)) :
    #(tables q) = ℵ₀ := by
  have inf : (tables q).Infinite :=
    fun finite => bad ((handoff_iff q eq).mpr ((small_iff q).mpr finite))
  let ic := (countable_tables q eq).to_subtype
  let ii := inf.to_subtype
  exact mk_eq_aleph0 _

theorem drawer_price (I : Type) : #(tables (drawer (I := I))) = ℵ₀ :=
  exact_handoff _ (individually I) (no_common I)

end LimitDesk
#print axioms LimitDesk.small_iff
#print axioms LimitDesk.each_table
#print axioms LimitDesk.countable_tables
#print axioms LimitDesk.common_implies_small
#print axioms LimitDesk.handoff_iff
#print axioms LimitDesk.exact_handoff
#print axioms LimitDesk.drawer_price
