import Swaps

namespace Hidden
open SameUniverse Direct
universe u
variable {M : Type u} {R : M → M → Prop}

theorem iterates {s : M → M} {z : M} (hi : Function.Injective s)
    (hz : ∀ x, s x ≠ z) : Function.Injective (fun i : ℕ => s^[i] z) := by
  intro i
  induction i with
  | zero =>
    rintro (_|j) h
    · rfl
    · exact (hz _ (by simpa [Function.iterate_succ_apply'] using h.symm)).elim
  | succ i ih =>
    rintro (_|j) h
    · exact (hz _ (by simpa [Function.iterate_succ_apply'] using h)).elim
    · simp only [Function.iterate_succ_apply'] at h
      exact congrArg Nat.succ (ih (hi h))

/-- Empty, universal, and an infinite list of pairwise different objects
taken at even indices of the singleton chain. They omit V and one another. -/
theorem chain (h : NF R) [Nonempty M] :
    ∃ (V : M) (c : ℕ → M), (∀ z, R z V) ∧ Function.Injective c ∧
      (∀ i j, ¬ R (c i) (c j)) ∧ (∀ i, ¬ R V (c i)) := by
  obtain ⟨u⟩ := ‹Nonempty M›
  obtain ⟨e,he⟩ := h.comp (fun _ => u) .bot ⟨fun _ => 0,trivial⟩ 0
  obtain ⟨V,hV⟩ := h.comp (fun _ => u) (.eq 0 0) ⟨fun _ => 0,rfl⟩ 0
  have empty : ∀ z, ¬R z e := fun z => (he z).mp
  have full : ∀ z, R z V := fun z => (hV z).mpr rfl
  have singles (a : M) : ∃ y, ∀ z, R z y ↔ z = a := by
    obtain ⟨y,hy⟩ := h.comp (fun _ => a) (.eq 0 1) ⟨fun _ => 0,rfl⟩ 0
    exact ⟨y,fun z => by simpa [Form.holds, Form.eval] using hy z⟩
  choose s hs using singles
  have hi : Function.Injective s := by
    intro a b hab
    exact (hs b a).mp (hab ▸ (hs a a).mpr rfl)
  have hz (x) : s x ≠ e := fun eq => empty x (eq ▸ (hs x x).mpr rfl)
  let c := fun i : ℕ => s^[i] e
  have inj : Function.Injective c := iterates hi hz
  have step (n : ℕ) : c (n+1) = s (c n) := Function.iterate_succ_apply' _ _ _
  have no (i) : ¬ R (c i) (c i) := by
    cases i with
    | zero => exact empty e
    | succ j =>
      intro r
      have : c (j+1) = c j := (hs _ _).mp (by rwa [← step])
      exact Nat.succ_ne_self _ (inj this)
  have tiny (j) : ¬ R V (c j) := by
    cases j with
    | zero => exact empty V
    | succ j =>
      rw [step, hs]
      exact fun hVj => no j (hVj ▸ full V)
  refine ⟨V,fun i => c (2*i),full,?_,?_,fun i => tiny _⟩
  · intro i j he
    have := inj he
    omega
  · intro i j
    cases j with
    | zero => exact empty _
    | succ j =>
      change ¬ R (c (2*i)) (c (2*(j+1)))
      rw [show 2*(j+1) = (2*j+1)+1 by omega, step, hs]
      exact fun he => by have := inj he; omega

/-- Even with finitely many named sets, obtain a common membership
profile on an infinite subsequence of the singleton chain. -/
theorem same_colour (h : NF R) [Nonempty M] {m : ℕ} (p : Fin m → M) :
    ∃ (V : M) (c : ℕ → M), (∀ z, R z V) ∧ Function.Injective c ∧
      (∀ i j, ¬ R (c i) (c j)) ∧ (∀ i, ¬ R V (c i)) ∧
      ∀ i j k, R (c i) (p k) ↔ R (c j) (p k) := by
  classical
  obtain ⟨V,s,full,inj,no,small⟩ := chain h
  let colour := fun n k => decide (R (s n) (p k))
  obtain ⟨b,inf⟩ := Finite.exists_infinite_fiber colour
  letI := inf
  let e := Infinite.natEmbedding (colour ⁻¹' {b})
  refine ⟨V,fun i => s (e i).val,full,inj.comp (Subtype.val_injective.comp e.injective),
    fun _ _ => no _ _,fun _ => small _,?_⟩
  intro i j k
  have hv (n : ℕ) : colour (e n).val = b := (e n).property
  have he := congrFun ((hv i).trans (hv j).symm) k
  simpa [colour] using he

end Hidden
