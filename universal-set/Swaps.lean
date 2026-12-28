import Names

/- Finite transpositions acting on sets in the actual Direct.NF scheme.
   We never postulate a set coding the singleton map or the predicate x ∈ x. -/
namespace Hidden
open SameUniverse Direct Boffa.MembershipLanguage
universe u
variable {M : Type u} {R : M → M → Prop}

/-- A cone with an extra point. The free element has type 1, the cone
    parameter type 0, and the extra point type 1. -/
theorem cone (h : NF R) (a b : M) : ∃ t, ∀ z, R z t ↔ R a z ∨ z = b := by
  let p : Form := .imp (.imp (.mem 1 0) .bot) (.eq 0 2)
  let v : ℕ → M := fun i => if i = 1 then a else b
  have st : p.Strat (fun i => if i = 1 then 0 else 1) := by
    exact ⟨⟨rfl,trivial⟩, rfl⟩
  obtain ⟨t,ht⟩ := h.comp v p ⟨_,st⟩ 0
  refine ⟨t,fun z => (ht z).trans ?_⟩
  change (¬ R a z → z = b) ↔ _
  by_cases e : R a z <;> simp [e]

def condForm (p t e : Form) : Form :=
  .imp (.imp (.imp p t) (.imp (.imp (.imp p .bot) e) .bot)) .bot

theorem condStrat {p t e : Form} {s : ℕ → ℕ} (hp : p.Strat s) (ht : t.Strat s)
    (he : e.Strat s) : (condForm p t e).Strat s :=
  ⟨⟨⟨hp,ht⟩,⟨⟨⟨hp,trivial⟩,he⟩,trivial⟩⟩,trivial⟩

theorem condHolds (p t e : Form) (v : ℕ → M) [Decidable (p.holds R v)] :
    (condForm p t e).holds R v ↔ (if p.holds R v then t.holds R v else e.holds R v) := by
  change (¬ ((p.holds R v → t.holds R v) → ¬ (¬ p.holds R v → e.holds R v))) ↔ _
  by_cases hp : p.holds R v <;> simp [hp]

section
variable [DecidableEq M]

theorem exchange (h : NF R) (a b y : M) :
    ∃ t, ∀ z, R z t ↔ R (Equiv.swap a b z) y := by
  classical
  let p := condForm (.eq 0 1) (.mem 2 3) (condForm (.eq 0 2) (.mem 1 3) (.mem 0 3))
  let v : ℕ → M := fun i => if i = 1 then a else if i = 2 then b else y
  have st : p.Strat (fun i => if i = 3 then 1 else 0) := by
    refine condStrat ?_ ?_ (condStrat ?_ ?_ ?_) <;> rfl
  obtain ⟨t,ht⟩ := h.comp v p ⟨_,st⟩ 0
  refine ⟨t,fun z => (ht z).trans ?_⟩
  dsimp only [p]
  rw [condHolds, condHolds]
  simp only [Form.holds, Form.eval, v, Function.update_apply, Equiv.swap_apply_def]
  by_cases u : z = a <;> by_cases w : z = b <;> simp_all

def OrderSame (R : M → M → Prop) (F : M ≃ M) : Prop :=
  ∀ y z, Subset R (F y) (F z) ↔ Subset R y z

theorem liftSwap (h : NF R) (a b : M) : ∃ F : M ≃ M, OrderSame R F ∧
    (∀ x y, R x (F y) ↔ R (Equiv.swap a b x) y) ∧
    (∀ y, (R a y ↔ R b y) → F y = y) := by
  choose f hf using exchange h a b
  have inv : Function.Involutive f := by
    intro y
    apply h.ext
    intro x
    rw [hf, hf, Equiv.swap_apply_self]
  refine ⟨inv.toPerm f, ?_, fun x y => hf y x, ?_⟩
  · intro y z
    change (∀ x, R x (f y) → R x (f z)) ↔ _
    simp only [hf]
    exact ⟨fun g x => by simpa using g (Equiv.swap a b x),
      fun g x => g (Equiv.swap a b x)⟩
  · intro y same
    change f y = y
    apply h.ext
    intro x
    rw [hf]
    by_cases ha : x = a
    · subst x; rw [Equiv.swap_apply_left]; exact same.symm
    by_cases hb : x = b
    · subst x; rw [Equiv.swap_apply_right]; exact same
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]

end

/-- Isomorphic pullback gives exactly the same inclusion relation. -/
def pull (R : M → M → Prop) (F : M ≃ M) (x y : M) : Prop := R (F x) (F y)

theorem pull_nf (h : Scheme R) (F : M ≃ M) : Scheme (pull R F) :=
  move ⟨F.symm, fun x y => by simp [pull]⟩ h

theorem pull_order {F : M ≃ M} (ho : OrderSame R F) :
    ∀ x y, Subset (pull R F) x y ↔ Subset R x y := by
  intro x y
  rw [← ho x y]
  constructor
  · intro h z
    obtain ⟨u,rfl⟩ := F.surjective z
    exact h u
  · exact fun h z => h (F z)

end Hidden
