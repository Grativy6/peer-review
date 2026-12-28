import Handoff

/- The price of a one-way message, with no computability assumption.
Even a short second block can demand a large first message. -/
namespace LimitDesk
open Receipt Ordinal Cardinal
variable {I : Type}

def Sends (q : Question I) (M : Type) : Prop :=
  ∃ send : History I → M, ∃ readBack, Handoff q send readBack

theorem price (q : Question I) (M : Type) : Sends q M ↔ #(tables q) ≤ #M := by
  constructor
  · rintro ⟨send,readBack,ok⟩
    let table (m : M) := {s | readBack m s}
    have sub : tables q ⊆ Set.range table := by
      rintro _ ⟨h,rfl⟩
      exact ⟨send h,Set.ext fun s => ok h s⟩
    exact (mk_le_mk_of_subset sub).trans mk_range_le
  · intro e
    obtain ⟨pack⟩ := (Cardinal.le_def _ _).mp e
    let row (h : History I) : ↥(tables q) := ⟨response q h,⟨h,rfl⟩⟩
    let inhabited : Nonempty ↥(tables q) := ⟨row (follow (zeroRule I) ∅)⟩
    refine ⟨fun h => pack (row h),fun m s => s ∈ (Function.invFun pack m).val,?_⟩
    intro h s
    change s ∈ (Function.invFun pack (pack (row h))).val ↔ _
    rw [Function.leftInverse_invFun pack.injective (row h)]
    exact Iff.rfl

theorem countable_suffices (q : Question I) (h : Each q (ω+ω)) : Sends q ℕ := by
  rw [price,mk_nat]
  exact mk_le_aleph0_iff.mpr (countable_tables q h).to_subtype

abbrev Bits (b : ℕ) := Fin b → Bool
abbrev Keys (n : ℕ) := Set (Fin n)
abbrev Menu (n : ℕ) := Set (Keys n)

def take (n : ℕ) (s : Set ℕ) : Keys n := Fin.val ⁻¹' s

theorem same_tail (n : ℕ) (x y : Double I) (e : Same (ω+(n : Time)) x y) :
    book x = book y ∧ take n (tailBits x) = take n (tailBits y) := by
  have ht := ((prefix_iff (zeroRule (Items I)) x y n).mp ((second_view n x y).mp e)).2
  exact ⟨(limit_view x y).mp (shrink le_self_add e),
    Set.ext fun i => ht i.val i.isLt⟩

theorem menu_size (n : ℕ) : Fintype.card (Menu n) = 2^(2^n) := by
  rw [Fintype.card_set,Fintype.card_set,Fintype.card_fin]

/-- If n second-block answers suffice, sending one bit per possible
second-block prefix always works. -/
theorem bounded_budget (q : Question I) (n : ℕ)
    (deadline : ∀ x, Forced q x (ω + (n : Time))) : Sends q (Bits (2^n)) := by
  classical
  have few : tables q ⊆ Set.range (inflate n) := by
    rintro _ ⟨h,rfl⟩
    exact table_range fun s t same => deadline (join h s) (join h t)
      ((join_view _ _ _ _).mpr same)
  have same : Fintype.card (Menu n) = Fintype.card (Bits (2^n)) := by
    rw [menu_size,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [price,← mk_congr (Fintype.equivOfCardEq same)]
  exact (mk_le_mk_of_subset few).trans mk_range_le

/-- Reverse the drawer experiment. The first block contains a whole table
and the second block supplies its address. -/
noncomputable def slot (n : ℕ) (k : Keys n) := (Fintype.equivFin (Keys n) k).val

theorem slot_inj (n : ℕ) : Function.Injective (slot n) :=
  Fin.val_injective.comp (Fintype.equivFin (Keys n)).injective

def lookup (n : ℕ) (x : Double I) : Prop :=
  bit (book x) (slot n (take n (tailBits x)))

theorem lookup_ready (n : ℕ) (x : Double I) : Forced (lookup n) x (ω+(n : Time)) := by
  intro y h
  obtain ⟨b,k⟩ := same_tail n x y h
  rw [lookup,lookup,b,k]

def load (I : Type) {n : ℕ} (T : Menu n) : History I :=
  write (zeroRule I) ∅ (slot n '' T)

theorem lookup_at {n : ℕ} (T : Menu n) (k : Keys n) :
    lookup n (join (load I T) (Fin.val '' k)) ↔ k ∈ T := by
  have trim : take n (Fin.val '' k) = k := Set.preimage_image_eq _ Fin.val_injective
  have tail (h : History I) (s : Set ℕ) : tailBits (join h s) = s := dates _ _ _
  rw [lookup,book_join,tail,trim,← actual,load,dates]
  exact ⟨fun ⟨_,hm,e⟩ => (slot_inj n e) ▸ hm,fun m => ⟨k,m,rfl⟩⟩

/-- This question needs all 2^n bits even if the receiver gets an infinite tail. -/
theorem lookup_lower (n b : ℕ) (h : Sends (lookup (I := I) n) (Bits b)) : 2^n ≤ b := by
  classical
  obtain ⟨send,readBack,ok⟩ := h
  have inj : Function.Injective (fun T : Menu n => send (load I T)) := by
    intro S T e
    change send (load I S) = send (load I T) at e
    ext k
    rw [← lookup_at (I := I) S k,← lookup_at (I := I) T k,← ok,← ok,e]
  have le := Fintype.card_le_of_injective _ inj
  rw [menu_size,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

theorem seventeen_again (I : Type) :
    Sends (lookup (I := I) 17) (Bits 131072) ∧
    ∀ b, Sends (lookup (I := I) 17) (Bits b) → 131072 ≤ b :=
  ⟨bounded_budget _ _ (lookup_ready _),fun b h => lookup_lower 17 b h⟩

end LimitDesk
#print axioms LimitDesk.price
#print axioms LimitDesk.countable_suffices
#print axioms LimitDesk.bounded_budget
#print axioms LimitDesk.lookup_ready
#print axioms LimitDesk.lookup_at
#print axioms LimitDesk.lookup_lower
#print axioms LimitDesk.seventeen_again
