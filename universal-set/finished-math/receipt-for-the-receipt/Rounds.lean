import FinishedMath

/- Reuse the Department's file and old operations without changing them. -/
namespace Receipt
open FinishedMath
variable {I : Type}

/-- Round zero holds the original objects. Every later round adds one fresh receipt. -/
def Domain (I : Type) : ℕ → Type
  | 0 => I
  | k+1 => Option (Domain I k)

abbrev Page (I : Type) (k : ℕ) := Set (Domain I k)
abbrev Policy (I : Type) := ∀ k, Page I k → Prop

/-- Keep one row per original subset. A different rule can inspect the entire
current row at every stage. True puts the next receipt on that row. -/
def keep (p : Policy I) (A : Set I) : (k : ℕ) → Page I k
  | 0 => A
  | k+1 => file (p k) (keep p A k)

def office (p : Policy I) (k : ℕ) (A : Set I) := keep p A k

theorem labels_survive (p : Policy I) (k : ℕ) : Function.Injective (office p k) := by
  intro A B
  change keep p A k = keep p B k → A = B
  induction k with
  | zero => exact id
  | succ k ih =>
    intro h
    rw [keep, keep] at h
    exact ih (congrArg (@old (Domain I k)) h)

theorem domain_finite [Finite I] (k : ℕ) : Finite (Domain I k) := by
  induction k with
  | zero => exact (inferInstance : Finite I)
  | succ k ih =>
    change Finite (Option (Domain I k))
    let := ih
    infer_instance

theorem domain_size [Finite I] (k : ℕ) :
    Nat.card (Domain I k) = Nat.card I + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let := domain_finite (I := I) k
    let := Fintype.ofFinite (Domain I k)
    change Nat.card (Option (Domain I k)) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, ih]
    omega

theorem total_pages [Finite I] (k : ℕ) :
    Nat.card (Page I k) = 2 ^ (Nat.card I + k) := by
  classical
  let := domain_finite (I := I) k
  let := Fintype.ofFinite (Domain I k)
  rw [← domain_size]
  change Nat.card (Set (Domain I k)) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

theorem filed [Finite I] (p : Policy I) (k : ℕ) :
    Nat.card (Set.range (office p k)) = 2 ^ Nat.card I := by
  classical
  let := Fintype.ofFinite I
  rw [← Nat.card_congr (Equiv.ofInjective _ (labels_survive p k)),
    Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

theorem missed [Finite I] (p : Policy I) (k : ℕ) :
    Nat.card {B : Page I k // B ∉ Set.range (office p k)} =
    2 ^ (Nat.card I + k) - 2 ^ Nat.card I := by
  classical
  let := domain_finite (I := I) k
  let := Fintype.ofFinite (Domain I k)
  rw [← total_pages, ← filed p k]
  rw [Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun B => B ∈ Set.range (office p k)),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- An office that restored all the missing pages at k has to add this many
more at the very next round. Apply the previous review's actual theorem. -/
theorem next_repair [Finite I] (p : Policy I) (k : ℕ) :
    Nat.card {B : Page I (k+1) // B ∉ Set.range (file (p k))} =
    2 ^ (Nat.card I + k) := by
  classical
  let := domain_finite (I := I) k
  let := Fintype.ofFinite (Domain I k)
  change Nat.card {B : Set (Option (Domain I k)) // B ∉ Set.range (file (p k))} = _
  rw [← domain_size, Nat.card_eq_fintype_card, how_many, Nat.card_eq_fintype_card]

theorem second_receipt (p : Policy (Fin 17)) :
    Nat.card (Page (Fin 17) 2) = 524288 ∧
    Nat.card (Set.range (office p 2)) = 131072 ∧
    Nat.card {B : Page (Fin 17) 2 // B ∉ Set.range (office p 2)} = 393216 ∧
    Nat.card {B : Page (Fin 17) 2 // B ∉ Set.range (file (p 1))} = 262144 := by
  rw [total_pages, filed, missed, next_repair, Nat.card_fin]
  decide

end Receipt
#print axioms Receipt.labels_survive
#print axioms Receipt.total_pages
#print axioms Receipt.filed
#print axioms Receipt.missed
#print axioms Receipt.next_repair
#print axioms Receipt.second_receipt
