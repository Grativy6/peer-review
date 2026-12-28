import Reservoir

/- Finite choices of self-membership in a single, pointwise unchanged
   inclusion order. The coding is external, over models of Quine's NF. -/
namespace Hidden
open SameUniverse Direct Boffa.MembershipLanguage
universe u
variable {M : Type u} {R : M → M → Prop}

theorem act (h : NF R) {m : ℕ} (p : Fin m → M)
    (c : ℕ → M) (inj : Function.Injective c)
    (same : ∀ i j k, R (c i) (p k) ↔ R (c j) (p k))
    (bit : ℕ → Bool) (n : ℕ) :
    ∃ F : M ≃ M, OrderSame R F ∧ (∀ i, F (p i) = p i) ∧
      (∀ z, (∀ j, z ≠ c j) → ∀ y, R z (F y) ↔ R z y) ∧
      (∀ i y, R (c (2*i)) (F y) ↔
        R (if i < n ∧ bit i = true then c (2*i+1) else c (2*i)) y) := by
  classical
  induction n with
  | zero =>
    refine ⟨Equiv.refl _,fun _ _ => Iff.rfl, fun _ => rfl,fun _ _ _ => Iff.rfl,?_⟩
    simp
  | succ n ih =>
    obtain ⟨F,ord,fix,out,old⟩ := ih
    by_cases b : bit n = true
    · obtain ⟨G,og,move,held⟩ := liftSwap h (c (2*n)) (c (2*n+1))
      refine ⟨G.trans F, fun x y => (ord _ _).trans (og _ _), ?_, ?_, ?_⟩
      · intro i
        change F (G (p i)) = _
        rw [held _ (same _ _ i),fix]
      · intro z hz y
        change R z (F (G y)) ↔ _
        rw [out z hz, move, Equiv.swap_apply_of_ne_of_ne (hz _) (hz _)]
      · intro i y
        change R _ (F (G y)) ↔ _
        rw [old, move]
        by_cases hi : i = n
        · subst i; simp [b]
        · have aa : c (2*i) ≠ c (2*n) := fun e => hi (by have := inj e; omega)
          have ab : c (2*i) ≠ c (2*n+1) := fun e => by have := inj e; omega
          have ba : c (2*i+1) ≠ c (2*n) := fun e => by have := inj e; omega
          have bb : c (2*i+1) ≠ c (2*n+1) := fun e => hi (by have := inj e; omega)
          simp only [show i < n+1 ↔ i < n by omega]
          split
          · rw [Equiv.swap_apply_of_ne_of_ne ba bb]
          · rw [Equiv.swap_apply_of_ne_of_ne aa ab]
    · refine ⟨F,ord,fix,out,fun i y => (old i y).trans ?_⟩
      by_cases hi : i = n
      · subst i; simp [b]
      · simp only [show i < n+1 ↔ i < n by omega]

/-- Every finite list of parameters can be fixed in advance. The same
    test points work for every finite length and every requested pattern. -/
theorem independent (h : Scheme R) {m : ℕ} (p : Fin m → M) :
    ∃ t : ℕ → M, ∀ k : ℕ, ∀ bits : Fin k → Bool,
      ∃ F : M ≃ M, OrderSame R F ∧ (∀ i, F (p i) = p i) ∧
        ∀ i : Fin k, R (F (t i.val)) (F (t i.val)) ↔ bits i = true := by
  obtain ⟨ne,hR⟩ := all_three.mp h
  letI := ne
  obtain ⟨V,c,full,inj,no,small,same⟩ := same_colour hR p
  choose t ht using (fun i : ℕ => cone hR (c (2*i)) (c (2*i+1)))
  refine ⟨t, ?_⟩
  intro k bits
  let bit := fun i : ℕ => if hi : i < k then bits ⟨i,hi⟩ else false
  obtain ⟨F,ord,fix,out,rd⟩ := act hR p c inj same bit k
  refine ⟨F,ord,fix,?_⟩
  intro i
  let j := i.val
  have hV : ∀ n, V ≠ c n := fun n eq => small n (eq ▸ full V)
  have mem : R V (F (t j)) := (out _ hV _).mpr ((ht j V).mpr (.inl (full _)))
  have away : ∀ n, F (t j) ≠ c n := fun n eq => small n (eq ▸ mem)
  have diff : c (2*j) ≠ c (2*j+1) := fun e => by have := inj e; omega
  change R (F (t j)) (F (t j)) ↔ _
  rw [out _ away, ht, or_iff_left (away _), rd, ht]
  have b : bit j = bits i := by simp [bit,j]
  rw [b]
  simp [show j < k from i.isLt, diff, no]
  cases bits i <;> simp [diff, no]

/-- Here the test objects keep their labels. Only the membership relation
    changes. Even the entire old inclusion table and the induced membership
    table on all the named parameters are identical. -/
theorem transcript (h : Scheme R) {m : ℕ} (p : Fin m → M) :
    ∃ t : ℕ → M, ∀ k : ℕ, ∀ bits : Fin k → Bool,
      ∃ S : M → M → Prop, Scheme S ∧ Nonempty (MembershipIso R S) ∧
        (∀ x y, Subset S x y ↔ Subset R x y) ∧
        (∀ i j, S (p i) (p j) ↔ R (p i) (p j)) ∧
        ∀ i : Fin k, S (t i.val) (t i.val) ↔ bits i = true := by
  obtain ⟨t,ht⟩ := independent h p
  refine ⟨t,fun k b => ?_⟩
  obtain ⟨F,ord,fix,read⟩ := ht k b
  exact ⟨pull R F, pull_nf h F, ⟨⟨F.symm,fun x y => by simp [pull]⟩⟩,
    pull_order ord,fun i j => by simp [pull,fix],read⟩

end Hidden
