import Count

/- Adapt the PEACHES B99 interview to an arbitrary number of binary cells.
A leaf may stop early. The index is a worst-case budget. -/
namespace ArrowGrid
variable {n k d : ℕ} {α : Type}

inductive Plan (n : ℕ) (α : Type) : ℕ → Type
  | stop {k} (answer : α) : Plan n α k
  | ask {k} (cell : Cell n) (next : Bool → Plan n α k) : Plan n α (k+1)

namespace Plan

def run (M : Grid n) : {k : ℕ} → Plan n α k → α
  | _, .stop x => x
  | _, .ask p next => run M (next (read M p))

def replies (M : Grid n) : {k : ℕ} → Plan n α k → Word k
  | _, .stop _ => fun _ => false
  | _, .ask p next => Fin.cons (α := fun _ => Bool) (read M p) (replies M (next (read M p)))

theorem same (M N : Grid n) (P : Plan n α k) :
    replies M P = replies N P → run M P = run N P := by
  induction P with
  | stop => exact fun _ => rfl
  | ask p next ih =>
    simp only [replies, run, Fin.cons_inj]
    rintro ⟨bit,tail⟩
    rw [bit] at tail ⊢
    exact ih _ tail

/-- Ask a fixed list, then let the entire reply word choose the next plan. -/
def batch : {k : ℕ} → (Fin k → Cell n) → (Word k → Plan n α d) → Plan n α (d+k)
  | 0, _, finish => finish (fun i => Fin.elim0 i)
  | _+1, sheet, finish =>
    .ask (sheet 0) fun b =>
      batch (fun i => sheet i.succ) (fun w => finish (Fin.cons (α := fun _ => Bool) b w))

theorem run_batch (M : Grid n) (sheet : Fin k → Cell n) (finish : Word k → Plan n α d) :
    run M (batch sheet finish) = run M (finish (fun i => read M (sheet i))) := by
  induction k with
  | zero =>
    rw [batch]
    have e : (fun i : Fin 0 => (Fin.elim0 i : Bool)) = (fun i => read M (sheet i)) :=
      funext fun i => Fin.elim0 i
    rw [e]
  | succ k ih =>
    rw [batch, run, ih]
    exact congrArg (fun x => run M (finish x))
      (Fin.cons_self_tail (α := fun _ => Bool) (fun i => read M (sheet i)))

def visited (M : Grid n) : {k : ℕ} → Plan n α k → Finset (Cell n)
  | _, .stop _ => ∅
  | _, .ask p next => insert p (visited M (next (read M p)))

theorem visits (M : Grid n) (P : Plan n α k) : (visited M P).card ≤ k := by
  induction P with
  | stop => simp [visited]
  | ask p next ih =>
    rw [visited]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih _) 1)

/-- The next question cannot depend on a cell the plan never saw. -/
theorem replay (M N : Grid n) (P : Plan n α k)
    (h : ∀ p ∈ visited M P, read M p = read N p) : run M P = run N P := by
  induction P with
  | stop => rfl
  | ask p next ih =>
    rw [visited] at h
    have bit := h p (Finset.mem_insert_self _ _)
    rw [run, run, ← bit]
    exact ih _ (fun q hq => h q (Finset.mem_insert_of_mem hq))

end Plan

def Recovers (P : Plan n (Grid n) k) : Prop := ∀ M, Graded M → P.run M = M

theorem adaptive_lower (hn : 2 ≤ n) (P : Plan n (Grid n) k) (h : Recovers P) :
    n+1 ≤ k := by
  apply bit_bound hn (fun M => P.replies M)
  intro M N hm hn' same
  exact (h M hm).symm.trans ((Plan.same M N P same).trans (h N hn'))

/-- Ask one crossing if the diagonal is mixed. A uniform diagonal is decisive. -/
def finish (a : Fin n) (w : Word n) : Plan n (Grid n) 1 :=
  match (List.finRange n).find? (fun j => w a != w j) with
  | none => .stop (rows w)
  | some j => .ask (a,j) fun b => .stop (if b = w a then rows w else cols w)

def interview (a : Fin n) : Plan n (Grid n) (1+n) :=
  Plan.batch (fun i => (i,i)) (finish a)

theorem adaptive_upper (a : Fin n) : Recovers (interview a) := by
  intro M hm
  rw [interview, Plan.run_batch]
  change Plan.run M (finish a (diag M)) = M
  unfold finish
  split
  next h =>
    have e (j : Fin n) : diag M a = diag M j := by
      have hj := (List.find?_eq_none.mp h) j (List.mem_finRange j)
      simpa using hj
    rw [Plan.run]
    rcases (shape M).mp hm with r|c
    · exact r.symm
    · apply Eq.trans _ c.symm
      exact funext fun i => funext fun j => (e i).symm.trans (e j)
  next j h =>
    have diff : diag M a ≠ diag M j := by simpa using List.find?_some h
    rw [Plan.run, Plan.run]
    rcases (shape M).mp hm with r|c
    · have e : read M (a,j) = diag M a := congrFun (congrFun r a) j
      rw [if_pos e]
      exact r.symm
    · have e : read M (a,j) = diag M j := congrFun (congrFun c a) j
      rw [if_neg (e ▸ Ne.symm diff : read M (a,j) ≠ diag M a)]
      exact c.symm

end ArrowGrid
