import Bridge
import Mathlib.Data.Fintype.Pigeonhole

open Boffa.MembershipLanguage Direct.DB
namespace SameUniverse
universe u
variable {M : Type u} {R : M → M → Prop}

def enter (ρ : ℕ → ℕ) (i : ℕ) (j : ℕ) := if j = i then 0 else ρ j + 1

def bind : Direct.Form → (ℕ → ℕ) → D
  | .bot, _ => .bot
  | .eq i j, ρ => .eq (ρ i) (ρ j)
  | .mem i j, ρ => .mem (ρ i) (ρ j)
  | .imp p q, ρ => .imp (bind p ρ) (bind q ρ)
  | .ex i p, ρ => .ex (bind p (enter ρ i))

theorem changeNames {X : Type u} (v : ℕ → X) (ρ : ℕ → ℕ) (i : ℕ) (x : X) :
    (fun j => push x v (enter ρ i j)) = Function.update (fun j => v (ρ j)) i x := by
  funext j
  by_cases h : j = i
  · subst j; simp [enter, push]
  · simp [enter, push, h, Function.update_of_ne h]

theorem typed (p : Direct.Form) (ρ t : ℕ → ℕ)
    (h : p.Strat (fun j => t (ρ j))) : (bind p ρ).Strat t := by
  induction p generalizing ρ t with
  | bot | eq | mem => exact h
  | imp p q ih jh => exact ⟨ih ρ t h.1, jh ρ t h.2⟩
  | ex i p ih =>
    refine ⟨t (ρ i), ih _ _ ?_⟩
    rw [changeNames]
    simpa using (show p.Strat (fun j => t (ρ j)) from h)

theorem truth (R : M → M → Prop) (p : Direct.Form) (ρ : ℕ → ℕ) (v : ℕ → M) :
    (bind p ρ).holds R v ↔ p.holds R (fun j => v (ρ j)) := by
  induction p generalizing ρ v with
  | bot | eq | mem => rfl
  | imp p q ih jh => exact imp_congr (ih ρ v) (jh ρ v)
  | ex i p ih =>
    change (∃ x, (bind p (enter ρ i)).holds R (push x v)) ↔
      (∃ x, p.holds R (Function.update (fun j => v (ρ j)) i x))
    exact exists_congr fun x => (ih _ _).trans (by rw [changeNames])

theorem named_iff : Direct.NF R ↔ Model R := by
  refine ⟨Direct.NF.deBruijn, fun db => ⟨db.ext, ?_⟩⟩
  rintro v p ⟨t,ht⟩ i
  obtain ⟨y,hy⟩ := db.comp v (bind p id) ⟨t, typed p id t ht⟩ i
  exact ⟨y, fun x => (hy x).trans (truth R p id _)⟩

theorem all_three : Scheme R ↔ Nonempty M ∧ Direct.NF R := by
  rw [iff_db, named_iff]

/-- Transport the arity-indexed scheme along an arbitrary isomorphism.
The membership relation need not be well founded. -/
theorem move {S : M → M → Prop} (e : MembershipIso R S) (h : Scheme R) : Scheme S := by
  refine ⟨?_,?_⟩
  · intro a b hab
    obtain ⟨i,rfl⟩ := e.toEquiv.surjective a
    obtain ⟨j,rfl⟩ := e.toEquiv.surjective b
    exact congrArg e.toEquiv (h.1 i j fun x =>
      (e.map_mem x i).symm.trans ((hab _).trans (e.map_mem x j)))
  · intro n p hp v
    let w := fun i => e.toEquiv.symm (v i)
    obtain ⟨y,hy⟩ := h.2 n p hp w
    refine ⟨e.toEquiv y, ?_⟩
    intro x
    obtain ⟨z,rfl⟩ := e.toEquiv.surjective x
    have ht := realize_iso e p (extend z w)
    rw [map_extend] at ht
    have hv : (fun i => e.toEquiv (w i)) = v := funext fun i => e.toEquiv.apply_symm_apply _
    rw [hv] at ht
    exact (e.map_mem z y).trans ((hy z).trans ht.symm)

end SameUniverse
