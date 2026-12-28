import Grid

namespace ArrowGrid
variable {n : ℕ}

def catalog (n : ℕ) : Finset (Grid n) :=
  (Finset.univ.image rows) ∪ (Finset.univ.image cols)

theorem listed (M : Grid n) : M ∈ catalog n ↔ Graded M := by
  simp only [catalog, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨u,rfl⟩|⟨u,rfl⟩)
    · exact rows_ok u
    · exact cols_ok u
  · intro h
    rcases (shape M).mp h with h|h
    · exact Or.inl ⟨_,h.symm⟩
    · exact Or.inr ⟨_,h.symm⟩

def flat (n : ℕ) (b : Bool) : Grid n := fun _ _ => b

/-- The only double listings are the two monochrome squares. -/
theorem census (a : Fin n) : (catalog n).card + 2 = 2^n + 2^n := by
  have common : (Finset.univ.image (@rows n)) ∩ (Finset.univ.image (@cols n)) =
      {flat n true, flat n false} := by
    ext M
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨u,rfl⟩,⟨v,hv⟩⟩
      have hv' (i : Fin n) : u i = v a := congrFun (congrFun hv.symm i) a
      have e : rows u = flat n (v a) := funext fun i => funext fun _ => hv' i
      cases f : v a <;> simp [f] at e <;> simp [e]
    · rintro (rfl|rfl)
      · exact ⟨⟨fun _ => true,rfl⟩,⟨fun _ => true,rfl⟩⟩
      · exact ⟨⟨fun _ => false,rfl⟩,⟨fun _ => false,rfl⟩⟩
  have ri : Function.Injective (@rows n) := fun _ _ h => funext fun i => congrFun (congrFun h i) i
  have ci : Function.Injective (@cols n) := fun _ _ h => funext fun i => congrFun (congrFun h i) i
  have neq : flat n true ≠ flat n false := fun h => Bool.noConfusion (congrFun (congrFun h a) a)
  have e := Finset.card_union_add_card_inter (Finset.univ.image (@rows n))
    (Finset.univ.image (@cols n))
  rw [common, Finset.card_pair neq, Finset.card_image_of_injective _ ri,
    Finset.card_image_of_injective _ ci] at e
  simpa only [catalog, Word, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] using e

theorem census17 : (catalog 17).card = 262142 := by
  have e := census (0 : Fin 17)
  omega

/-- Even an unrestricted k-bit message must separate the valid inputs. -/
theorem bit_bound (hn : 2 ≤ n) {k : ℕ} (code : Grid n → Word k)
    (faithful : ∀ M N, Graded M → Graded N → code M = code N → M = N) :
    n + 1 ≤ k := by
  have inj : Function.Injective (fun x : ↥(catalog n) => code x.val) := by
    intro x y he
    exact Subtype.ext (faithful _ _ ((listed _).mp x.property) ((listed _).mp y.property) he)
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Word, Fintype.card_coe, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at bound
  have e := census (⟨0, by omega⟩ : Fin n)
  have big : 2^1 < (2:ℕ)^n := Nat.pow_lt_pow_right (by decide) (by omega)
  by_contra h
  have small : 2^k ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end ArrowGrid
