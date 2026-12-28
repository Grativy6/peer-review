import Matrix

open SameUniverse Direct Boffa.MembershipLanguage
namespace Hidden
universe u
variable {M : Type u} {R : M → M → Prop}

/-- Exact external information retained under the change of membership. -/
def Keeps {m : ℕ} (p : Fin m → M) (R S : M → M → Prop) : Prop :=
  Scheme S ∧ Nonempty (MembershipIso R S) ∧
    (∀ x y, Subset S x y ↔ Subset R x y) ∧
    (∀ i j, S (p i) (p j) ↔ R (p i) (p j))

/-- One fixed list of distinct probes outside the named objects.
All 2^(k*k) directed diagrams, including loops, occur on this same list. -/
theorem window (h : Scheme R) {m : ℕ} (p : Fin m → M) (k : ℕ) :
    ∃ t : Fin k → M, Function.Injective t ∧ (∀ i j, t i ≠ p j) ∧
      ∀ G : Fin k → Fin k → Bool, ∃ S, Keeps p R S ∧
        ∀ i j, S (t i) (t j) ↔ G i j = true := by
  obtain ⟨t,ht⟩ := any_graph h p k
  refine ⟨t, ?_, ?_, ?_⟩
  · obtain ⟨F,_,_,test⟩ := ht (fun i j => decide (i = j))
    intro i j hij
    have a := (test i i).mpr (by simp)
    have b : R (F (t i)) (F (t j)) := by rwa [← hij]
    simpa using (test i j).mp b
  · obtain ⟨F,_,fx,f⟩ := ht (fun _ _ => false)
    obtain ⟨G,_,gx,g⟩ := ht (fun _ _ => true)
    intro i j e
    have pos := (g i i).mpr rfl
    have neg := f i i
    rw [e, gx] at pos
    rw [e, fx] at neg
    exact Bool.false_ne_true (neg.mp pos)
  · intro G
    obtain ⟨F,ord,fix,read⟩ := ht G
    exact ⟨pull R F, ⟨pull_nf h F, ⟨⟨F.symm,fun x y => by simp [pull]⟩⟩,
      pull_order ord,fun i j => by simp [pull,fix]⟩,read⟩

/-- Not a conditional assertion about a possibly empty collection of models. -/
theorem countable_witness :
    ∃ R : ℕ → ℕ → Prop, Scheme R ∧
      ∀ (m : ℕ) (p : Fin m → ℕ) (k : ℕ),
        ∃ t : Fin k → ℕ, Function.Injective t ∧ (∀ i j, t i ≠ p j) ∧
          ∀ G : Fin k → Fin k → Bool, ∃ S, Keeps p R S ∧
            ∀ i j, S (t i) (t j) ↔ G i j = true := by
  obtain ⟨E,f,_,_,_,_,hd,_⟩ := end_to_end
  exact ⟨_,ofDB hd,fun _ p k => window (ofDB hd) p k⟩

/-- In the ordinary first-order language with the binary symbol interpreted
as inclusion, no formula with finitely many parameters defines x ∈ x.
The attempted formula is not required to be stratified. -/
theorem no_formula (h : Scheme R) {m : ℕ} (v : Fin m → M) (q : H (m+1)) :
    ¬ ∀ x, R x x ↔ Realize (Subset R) q (extend x v) := by
  intro defn
  obtain ⟨t,ht⟩ := independent h v
  have fixed (b : Bool) : R (t 0) (t 0) ↔ b = true := by
    obtain ⟨F,ord,fix,read⟩ := ht 1 (fun _ => b)
    let e : MembershipIso (Subset R) (Subset R) := ⟨F,ord⟩
    have eq := realize_iso e q (extend (t 0) v)
    rw [map_extend] at eq
    have vv : (fun i => e.toEquiv (v i)) = v := funext fix
    rw [vv] at eq
    exact (defn _).trans (eq.symm.trans ((defn _).symm.trans (read 0)))
  exact Bool.false_ne_true ((fixed false).mp ((fixed true).mpr rfl))

/-- Recording the correspondence between objects and singletons suffices. -/
theorem singleton_reader (s : M → M) (hs : ∀ x z, R z (s x) ↔ z = x) (x y : M) :
    R x y ↔ Subset R (s x) y := by
  constructor
  · intro hx z hz
    rwa [(hs x z).mp hz]
  · intro sub
    exact sub _ ((hs x x).mpr rfl)

/-- Even an encoding tailored to the fixed order and named data has to
distinguish all graphs. The decoding equation is required for each G. -/
theorem price {k b : ℕ} (keep : (Fin k → Fin k → Bool) → (Fin b → Bool))
    (read : (Fin b → Bool) → Fin k → Fin k → Bool)
    (ok : ∀ G, read (keep G) = G) : k*k ≤ b := by
  have h := Fintype.card_le_of_injective keep (Function.LeftInverse.injective ok)
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h

theorem attainable (k : ℕ) :
    Nonempty ((Fin k → Fin k → Bool) ≃ (Fin (k*k) → Bool)) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul]

#print axioms Hidden.countable_witness
#print axioms Hidden.no_formula
#print axioms Hidden.price
#print axioms Hidden.attainable

end Hidden
