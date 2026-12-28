import Ledger

namespace Receipt
variable {I : Type}

/-- No new labels. Each original subset names precisely one permanent row. -/
def originals (p : Policy I) :
    Set I ≃ {h : History I // ∀ k, h.page k ∈ Set.range (office p k)} where
  toFun A := ⟨follow p A,fun _ => ⟨A,rfl⟩⟩
  invFun h := initial h.val
  left_inv _ := rfl
  right_inv h := Subtype.ext ((fixed_forever p _).mp h.property).symm

theorem fixed_size [Finite I] (p : Policy I) :
    Nat.card {h : History I // ∀ k, h.page k ∈ Set.range (office p k)} = 2 ^ Nat.card I := by
  classical
  let := Fintype.ofFinite I
  rw [← Nat.card_congr (originals p), Nat.card_eq_fintype_card,
    Fintype.card_set, Nat.card_eq_fintype_card]

/-- Every finite observation has a reachable archived and unarchived witness. -/
theorem collision [Finite I] (p : Policy I) (k : ℕ) (B : Page I k) :
    ∃ x y : History I, x.page k = B ∧ y.page k = B ∧ x ∈ archive p ∧ y ∉ archive p := by
  obtain ⟨x,hx,px⟩ := every_page p k B
  have ne : Cardinal.mk {y : History I // y.page k = B ∧ y ∉ archive p} ≠ 0 := by
    rw [(two_sizes p k B).2]
    exact Cardinal.continuum_ne_zero
  obtain ⟨⟨y,py,hy⟩⟩ := Cardinal.mk_ne_zero_iff.mp ne
  exact ⟨x,y,px,py,hx,hy⟩

/-- A judge sees the entire finite history through the current page.
The judge may answer yes, no or pending at any time. -/
abbrev Judge (I : Type) := ∀ k, Page I k → Option Bool

def Sound (p : Policy I) (judge : Judge I) : Prop :=
  ∀ (h : History I) (k : ℕ) (b : Bool), judge k (h.page k) = some b →
    (b = true ↔ h ∈ archive p)

/-- Departmental policy for certifying membership of the WHOLE infinite
history. A finite page's own availability is a different, decidable question. -/
theorem pending_only [Finite I] (p : Policy I) (judge : Judge I) :
    Sound p judge ↔ ∀ (k : ℕ) (B : Page I k), judge k B = none := by
  constructor
  · intro sound k B
    obtain ⟨x,y,e,f,hx,hy⟩ := collision p k B
    cases h : judge k B with
    | none => rfl
    | some b =>
      have yes := (sound x k b (by rw [e,h])).mpr hx
      have no := (sound y k b (by rw [f,h])).mp yes
      exact (hy no).elim
  · intro wait h k b offered
    rw [wait] at offered
    contradiction

/-- Supply one more piece of information: a known cutoff after which
all decisions follow the policy. This earns an affirmative answer. -/
theorem cutoff_certificate (p : Policy I) (x : History I) (k : ℕ)
    (certificate : ∀ i ≥ k, i ∉ deviations p x) : x ∈ archive p :=
  (eventually_follows p x).mpr ⟨k, fun i hi =>
    (appended_iff p x i).mp (certificate i hi)⟩

/-- An unbounded sequence of disagreements earns a negative answer. -/
theorem negative_certificate (p : Policy I) (x : History I) :
    x ∉ archive p ↔ ∀ k, ∃ i ≥ k, i ∈ deviations p x := by
  rw [eventually_follows]
  simp only [← appended_iff]
  push Not
  exact Iff.rfl

end Receipt
#print axioms Receipt.fixed_size
#print axioms Receipt.collision
#print axioms Receipt.pending_only
#print axioms Receipt.cutoff_certificate
#print axioms Receipt.negative_certificate
