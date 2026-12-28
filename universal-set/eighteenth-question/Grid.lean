import Direct.Binders
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/- Review 17. Each cell specifies the direction of one membership atom.
The two banks use disjoint names. A type assignment is a syntax check. -/
namespace ArrowGrid
open Direct.DB
abbrev Word (n : ℕ) := Fin n → Bool
abbrev Grid (n : ℕ) := Fin n → Fin n → Bool
abbrev Cell (n : ℕ) := Fin n × Fin n
variable {n : ℕ}

def rows (u : Word n) : Grid n := fun i _ => u i
def cols (u : Word n) : Grid n := fun _ j => u j
def diag (M : Grid n) : Word n := fun i => M i i
def read (M : Grid n) (p : Cell n) := M p.1 p.2

def Graded (M : Grid n) : Prop :=
  ∃ r c : Fin n → ℕ, ∀ i j,
    if M i j then c j = r i + 1 else r i = c j + 1

def atom (M : Grid n) (p : Cell n) : Formula :=
  if read M p then .mem p.1.val (n + p.2.val) else .mem (n + p.2.val) p.1.val

/-- Classical conjunction in the upstream primitive syntax. -/
def pack (M : Grid n) : List (Cell n) → Formula
  | [] => .imp .bot .bot
  | p :: ps => .imp (.imp (atom M p) (.imp (pack M ps) .bot)) .bot

def formula (M : Grid n) := pack M ((List.finRange n).product (List.finRange n))

theorem pack_strat (M : Grid n) (t : ℕ → ℕ) (ps : List (Cell n)) :
    (pack M ps).Strat t ↔ ∀ p ∈ ps, (atom M p).Strat t := by
  induction ps <;> simp_all [pack, Formula.Strat]

theorem pack_holds {α : Type*} (R : α → α → Prop) (v : ℕ → α)
    (M : Grid n) (ps : List (Cell n)) :
    (pack M ps).holds R v ↔ ∀ p ∈ ps, (atom M p).holds R v := by
  classical
  induction ps <;> simp_all [pack, Formula.holds]

private def levels (r c : Fin n → ℕ) (x : ℕ) : ℕ :=
  if h : x < n then r ⟨x,h⟩ else if h : x - n < n then c ⟨x-n,h⟩ else 0

theorem syntax_iff (M : Grid n) : (∃ t, (formula M).Strat t) ↔ Graded M := by
  have h (t : ℕ → ℕ) : (formula M).Strat t ↔ ∀ i j : Fin n,
      if M i j then t (n + j.val) = t i.val + 1 else t i.val = t (n + j.val) + 1 := by
    rw [formula, pack_strat]
    simp only [List.mem_product, List.mem_finRange, and_self, forall_const, Prod.forall]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    cases e : M i j <;> simp [atom, read, e, Formula.Strat]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨fun i => t i.val, fun j => t (n + j.val), (h t).mp ht⟩
  · rintro ⟨r,c,hc⟩
    refine ⟨levels r c, (h _).mpr ?_⟩
    intro i j
    simpa [levels, i.isLt, j.isLt, Nat.not_lt.mpr (Nat.le_add_right n j.val)] using hc i j

theorem rows_ok (u : Word n) : Graded (rows u) := by
  refine ⟨fun i => if u i then 0 else 2, fun _ => 1, ?_⟩
  intro i j
  cases e : u i <;> simp [rows,e]

theorem cols_ok (u : Word n) : Graded (cols u) := by
  refine ⟨fun _ => 1, fun j => if u j then 2 else 0, ?_⟩
  intro i j
  cases e : u j <;> simp [cols,e]

/-- A mixed row forces every row name to have the same level. -/
theorem shape (M : Grid n) :
    Graded M ↔ M = rows (diag M) ∨ M = cols (diag M) := by
  constructor
  · rintro ⟨r,c,h⟩
    by_cases uniform : ∀ i j, M i j = M i i
    · exact Or.inl (funext fun i => funext (uniform i))
    · push_neg at uniform
      obtain ⟨a,b,hab⟩ := uniform
      have h1 := h a b
      have h2 := h a a
      have gap : c b ≠ c a := by
        cases e : M a b <;> cases f : M a a <;> simp [e,f] at hab h1 h2 <;> omega
      have mid (i : Fin n) : r i = r a := by
        have h3 := h i b
        have h4 := h i a
        split at h1 <;> split at h2 <;> split at h3 <;> split at h4 <;> omega
      right
      funext i j
      have l := h i j
      have k := h j j
      rw [mid i] at l
      rw [mid j] at k
      change M i j = M j j
      cases e : M i j <;> cases f : M j j <;> simp [e,f] at l k ⊢ <;> omega
  · rintro (h|h)
    · exact h.symm ▸ rows_ok (diag M)
    · exact h.symm ▸ cols_ok (diag M)

theorem direct_classification (M : Grid n) :
    (∃ t, (formula M).Strat t) ↔ M = rows (diag M) ∨ M = cols (diag M) :=
  (syntax_iff M).trans (shape M)

end ArrowGrid
