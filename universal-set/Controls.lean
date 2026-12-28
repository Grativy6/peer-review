import Window

/- Statement-level controls for the two Lean 4.19 inputs. -/
namespace Controls
open Direct SameUniverse Boffa.MembershipLanguage

def reuse : Form := .imp (.ex 1 (.mem 1 0)) (.ex 1 (.mem 0 1))
def apart : Form := .imp (.ex 1 (.mem 1 0)) (.ex 2 (.mem 0 2))

theorem shadow {M : Type} (R : M → M → Prop) (v : ℕ → M) :
    reuse.holds R v ↔ apart.holds R v := by
  simp [reuse,apart,Form.holds,Form.eval]

theorem locally_typed : (bind reuse id).Strat (fun _ => 1) := by
  exact ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩

theorem globally_reused : ¬ ∃ t, reuse.Strat t := by
  rintro ⟨t,h⟩
  change t 0 = t 1 + 1 ∧ t 1 = t 0 + 1 at h
  omega

theorem freshened : ∃ t, apart.Strat t := by
  refine ⟨fun n => if n = 0 then 1 else if n = 1 then 0 else 2,?_⟩
  exact ⟨rfl,rfl⟩

theorem self_atom : ¬ ∃ t, (DB.Formula.mem 0 0).Strat t := by
  rintro ⟨t,h⟩
  change t 0 = t 0 + 1 at h
  omega

/-- This does not use a comprehension instance with x ∈ x. -/
theorem extremes {M : Type} {R : M → M → Prop} (s : Scheme R) :
    ∃ V e : M, (∀ x, R x V) ∧ (∀ x, ¬ R x e) ∧ R V V ∧ ¬R e e := by
  obtain ⟨V,hv⟩ := s.2 0 (.equal 0 0) ⟨fun _ => 0,rfl⟩ Fin.elim0
  obtain ⟨e,he⟩ := s.2 0 .falsum ⟨fun _ => 0,trivial⟩ Fin.elim0
  exact ⟨V,e,fun x => (hv x).mpr rfl,fun x => (he x).mp,(hv V).mpr rfl,(he e).mp⟩

theorem russell {M : Type} (R : M → M → Prop) :
    ¬ ∃ y, ∀ x, R x y ↔ ¬ R x x := by
  rintro ⟨y,hy⟩
  exact iff_not_self (hy y)

example : Fintype.card (Fin 17 → Fin 17 → Bool) = 2 ^ 289 := by
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul]

end Controls
