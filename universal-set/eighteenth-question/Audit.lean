import Interview
import Sealed

namespace ArrowGrid
variable {n k : ℕ}

/-- One cell where a row and a column both change. -/
def Corner (M : Grid n) : Prop :=
  ∃ i j b a, M i j ≠ M i b ∧ M i j ≠ M a j

theorem refutation (M : Grid n) : ¬Graded M ↔ Corner M := by
  rw [shape]
  constructor
  · intro bad
    have mr : ¬∀ i j, M i j = diag M i :=
      fun h => bad (.inl (funext fun i => funext (h i)))
    have mc : ¬∀ i j, M i j = diag M j :=
      fun h => bad (.inr (funext fun i => funext (h i)))
    push_neg at mr mc
    obtain ⟨i,b,hb⟩ := mr
    obtain ⟨a,j,ha⟩ := mc
    have row : ∃ y, M i j ≠ M i y := by
      by_cases e : M i j = M i b
      · exact ⟨i,fun f => hb (e.symm.trans f)⟩
      · exact ⟨b,e⟩
    have col : ∃ x, M i j ≠ M x j := by
      by_cases e : M i j = M a j
      · exact ⟨j,fun f => ha (e.symm.trans f)⟩
      · exact ⟨a,e⟩
    obtain ⟨y,hy⟩ := row
    obtain ⟨x,hx⟩ := col
    exact ⟨i,j,y,x,hy,hx⟩
  · rintro ⟨i,j,b,a,hb,ha⟩ (r|c)
    · rw [r] at hb
      exact hb rfl
    · rw [c] at ha
      exact ha rfl

/-- Any two actual observations extend, even if they share a variable. -/
theorem two_extend (M : Grid n) (p q : Cell n) :
    ∃ N, Graded N ∧ read N p = read M p ∧ read N q = read M q := by
  by_cases h : q.1 = p.1
  · exact ⟨cols (M p.1), cols_ok _, rfl, by simp [read,cols,h]⟩
  · refine ⟨rows (fun i => if i = p.1 then read M p else read M q), rows_ok _, ?_, ?_⟩ <;>
      simp [rows, read, h]

/-- Checking all but a single cell uniquely recovers any *promised* grid. -/
theorem one_erased (hn : 2 ≤ n) (p : Cell n) :
    Separates (Finset.univ.erase p) := by
  have other (i : Fin n) : ∃ j : Fin n, j ≠ i := by
    by_cases z : i.val = 0
    · exact ⟨⟨1,by omega⟩, by intro e; have := congrArg Fin.val e; simp [z] at this⟩
    · exact ⟨⟨0,by omega⟩, fun e => z (congrArg Fin.val e.symm)⟩
  obtain ⟨a,ha⟩ := other p.1
  obtain ⟨b,hb⟩ := other p.2
  rw [fixed_iff]
  intro u v h i j
  have col (i : Fin n) : u i = v b :=
    h (i,b) (Finset.mem_erase.mpr ⟨fun e => hb (congrArg Prod.snd e), Finset.mem_univ _⟩)
  have row (j : Fin n) : u a = v j :=
    h (a,j) (Finset.mem_erase.mpr ⟨fun e => ha (congrArg Prod.fst e), Finset.mem_univ _⟩)
  exact (col i).trans ((col a).symm.trans (row j))

def flip (M : Grid n) (p : Cell n) : Grid n :=
  fun i j => if (i,j) = p then !(M i j) else M i j

theorem any_flip (hn : 2 ≤ n) (M : Grid n) (h : Graded M) (p : Cell n) :
    ¬Graded (flip M p) := by
  intro bad
  have e := one_erased hn p M (flip M p) h bad (by
    intro q hq
    simp [read, flip, (Finset.mem_erase.mp hq).1])
  have f := congrArg (fun N => read N p) e
  simp [read, flip] at f

def Checks (P : Plan n Bool k) : Prop := ∀ M, P.run M = true ↔ Graded M

/-- Every accepting path must have visited every cell, in any order. -/
theorem all_seen (hn : 2 ≤ n) (P : Plan n Bool k) (ok : Checks P)
    (M : Grid n) (h : Graded M) : P.visited M = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro p
  by_contra missing
  have e := Plan.replay M (flip M p) P (by
    intro q hq
    have ne : q ≠ p := by rintro rfl; exact missing hq
    simp [read,flip,ne])
  exact any_flip hn M h p ((ok _).mp (e.symm.trans ((ok M).mpr h)))

theorem audit_lower (hn : 2 ≤ n) (P : Plan n Bool k) (ok : Checks P) : n*n ≤ k := by
  have v := Plan.visits (rows (fun _ => true)) P
  rw [all_seen hn P ok _ (rows_ok _)] at v
  simpa only [Cell,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using v

def check (M : Grid n) : Bool := decide (M = rows (diag M) ∨ M = cols (diag M))

theorem check_spec (M : Grid n) : check M = true ↔ (∃ t, (formula M).Strat t) := by
  rw [direct_classification, check, decide_eq_true_eq]

theorem audit_upper (n : ℕ) : ∃ P : Plan n Bool (n*n), Checks P := by
  let q : Cell n ≃ Fin (n*n) := Fintype.equivFinOfCardEq (by
    simp [Cell,Fintype.card_prod])
  have e : ∃ P : Plan n Bool (0+n*n), Checks P := by
    refine ⟨Plan.batch q.symm (fun w => .stop (check (fun i j => w (q (i,j))))), ?_⟩
    intro M
    rw [Plan.run_batch, Plan.run, check_spec, syntax_iff]
    simp [read]
  rw [Nat.zero_add] at e
  exact e

end ArrowGrid
