import Count

/- PEACHES B101's prewritten sheets, with one raw arrow per question.
Repeated questions do not change which pairs can be distinguished. -/
namespace ArrowGrid
variable {n : ℕ}

def Separates (S : Finset (Cell n)) : Prop :=
  ∀ M N, Graded M → Graded N → (∀ p ∈ S, read M p = read N p) → M = N

/-- A two-colouring constant across queried edges must be globally constant.
This is the cut criterion for connectivity on the two banks of names. -/
def Connected (S : Finset (Cell n)) : Prop :=
  ∀ u v : Word n, (∀ p ∈ S, u p.1 = v p.2) → ∀ i j, u i = v j

theorem fixed_iff (S : Finset (Cell n)) : Separates S ↔ Connected S := by
  constructor
  · intro sep u v agree i j
    exact congrFun (congrFun (sep _ _ (rows_ok u) (cols_ok v) agree) i) j
  · intro conn M N gm gn agree
    have rr (u v : Word n) (h : ∀ p ∈ S, u p.1 = v p.1) : rows u = rows v := by
      funext i j
      have e := conn (fun x => u x == v x) (fun _ => true)
        (fun p hp => beq_iff_eq.mpr (h p hp)) i j
      exact beq_iff_eq.mp e
    have cc (u v : Word n) (h : ∀ p ∈ S, u p.2 = v p.2) : cols u = cols v := by
      funext i j
      have e := conn (fun _ => true) (fun x => u x == v x)
        (fun p hp => (beq_iff_eq.mpr (h p hp)).symm) i j
      exact beq_iff_eq.mp e.symm
    rcases (shape M).mp gm with r|r <;> rcases (shape N).mp gn with c|c <;>
      rw [r,c] at agree ⊢
    · exact rr _ _ agree
    · exact funext fun i => funext fun j => conn (diag M) (diag N) agree i j
    · exact funext fun i => funext fun j =>
        (conn (diag N) (diag M) (fun p hp => (agree p hp).symm) i j).symm
    · exact cc _ _ agree

private theorem four (a b c d : Bool) (h : (a == b) = (c == d)) :
    (a == c) = (b == d) := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- One anchored colour and all edge agreements must encode all 2n colours. -/
theorem fixed_lower (a : Fin n) (S : Finset (Cell n)) (h : Separates S) :
    n+n ≤ S.card + 1 := by
  let flags : Word n × Word n → Bool × (↥S → Bool) :=
    fun x => (x.1 a, fun p => x.1 p.val.1 == x.2 p.val.2)
  have inj : Function.Injective flags := by
    rintro ⟨u,v⟩ ⟨w,z⟩ e
    have anchor : u a = w a := congrArg Prod.fst e
    have edge (p : Cell n) (hp : p ∈ S) : (u p.1 == v p.2) = (w p.1 == z p.2) :=
      congrFun (congrArg Prod.snd e) ⟨p,hp⟩
    have all := (fixed_iff S).mp h (fun i => u i == w i) (fun j => v j == z j)
      (fun p hp => four _ _ _ _ (edge p hp))
    have right (j : Fin n) : (v j == z j) = true := (all a j).symm.trans (beq_iff_eq.mpr anchor)
    exact Prod.ext (funext fun i => beq_iff_eq.mp ((all i a).trans (right a)))
      (funext fun j => beq_iff_eq.mp (right j))
  have e := Fintype.card_le_of_injective flags inj
  simp only [Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, Fintype.card_fin] at e
  by_contra bad
  have lt : (2:ℕ)^(S.card+1) < 2^(n+n) := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.pow_succ, Nat.pow_add, Nat.mul_comm _ 2] at lt
  exact (Nat.not_le.mpr lt) e

def cross (a : Fin n) : Finset (Cell n) :=
  (Finset.univ.image fun i => (i,a)) ∪ (Finset.univ.image fun j => (a,j))

theorem fixed_upper (a : Fin n) : Separates (cross a) ∧ (cross a).card + 1 = n+n := by
  constructor
  · rw [fixed_iff]
    intro u v h i j
    have col (i : Fin n) : u i = v a := h (i,a) (by simp [cross])
    have row (j : Fin n) : u a = v j := h (a,j) (by simp [cross])
    exact (col i).trans ((col a).symm.trans (row j))
  · have e := Finset.card_union_add_card_inter (Finset.univ.image fun i : Fin n => (i,a))
      (Finset.univ.image fun j : Fin n => (a,j))
    have both : (Finset.univ.image fun i : Fin n => (i,a)) ∩
        (Finset.univ.image fun j : Fin n => (a,j)) = {(a,a)} := by
      ext ⟨i,j⟩
      simp [eq_comm, and_comm]
    have inj1 : Function.Injective (fun i : Fin n => (i,a)) := fun _ _ he => congrArg Prod.fst he
    have inj2 : Function.Injective (fun j : Fin n => (a,j)) := fun _ _ he => congrArg Prod.snd he
    rw [both, Finset.card_singleton, Finset.card_image_of_injective _ inj1,
      Finset.card_image_of_injective _ inj2] at e
    simpa only [cross, Finset.card_univ, Fintype.card_fin] using e

end ArrowGrid
