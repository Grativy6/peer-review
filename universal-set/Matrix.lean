import Diagonal

namespace Hidden
open SameUniverse Direct Boffa.MembershipLanguage
universe u
variable {M : Type u} {R : M → M → Prop}

/- Construct the finite unions needed for the incidence matrix. -/

theorem join (h : NF R) (a b : M) : ∃ y, ∀ x, R x y ↔ R x a ∨ R x b := by
  let v : ℕ → M := fun i => if i = 1 then a else b
  let f : Form := .imp (.imp (.mem 0 1) .bot) (.mem 0 2)
  have hs : f.Strat (fun i => if i = 0 then 0 else 1) := ⟨⟨rfl,trivial⟩,rfl⟩
  obtain ⟨y,hy⟩ := h.comp v f ⟨_,hs⟩ 0
  refine ⟨y,fun x => (hy x).trans ?_⟩
  change (¬R x a → R x b) ↔ _
  by_cases e : R x a <;> simp [e]

theorem finite_join (h : NF R) [Nonempty M] {k : ℕ} (v : Fin k → M) (s : Finset (Fin k)) :
    ∃ t, ∀ z, R z t ↔ ∃ i ∈ s, R z (v i) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a⟩ := ‹Nonempty M›
    obtain ⟨z,hz⟩ := h.comp (fun _ => a) .bot ⟨fun _ => 0,trivial⟩ 0
    exact ⟨z, fun x => (hz x).trans (by simp [Form.holds, Form.eval])⟩
  | @insert i s _ ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨w,hw⟩ := join h (v i) t
    refine ⟨w,fun z => (hw z).trans ?_⟩
    rw [ht]
    simp

private def code {k : ℕ} (i j : Fin k) := Nat.pair i.val j.val

private theorem eq_code {k : ℕ} {i j x y : Fin k} :
    code i j = code x y ↔ i=x ∧ j=y := by
  simp [code,Nat.pair_eq_pair,Fin.ext_iff]

private theorem bits_at {k : ℕ} (G : Fin k → Fin k → Bool) :
    ∃ (n : ℕ) (g : ℕ → Bool), ∀ i j,
      code i j < n ∧ g (code i j) = G i j := by
  classical
  let f := fun p : Fin k × Fin k => code p.1 p.2
  let g := fun a => decide (∃ i j, a = code i j ∧ G i j = true)
  refine ⟨Finset.univ.sup f + 1,g,fun i j => ⟨?_,?_⟩⟩
  · exact Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ (i,j)))
  · simp [g,eq_code]

/-- Fix a tuple of old parameters p and a size k. Choose the k probes ONCE,
    before being told which directed graph (loops allowed) to display. -/
theorem any_graph (h : Scheme R) {m : ℕ} (p : Fin m → M) (k : ℕ) :
    ∃ t : Fin k → M, ∀ G : Fin k → Fin k → Bool,
      ∃ F : M ≃ M, OrderSame R F ∧ (∀ i, F (p i) = p i) ∧
        ∀ i j, R (F (t i)) (F (t j)) ↔ G i j = true := by
  classical
  obtain ⟨ne,hR⟩ := all_three.mp h
  letI := ne
  obtain ⟨V,c,full,inj,none,tiny,same⟩ := same_colour hR p
  let a := fun i j : Fin k => c (2*code i j)
  let b := fun i j : Fin k => c (2*code i j+1)
  choose u hu using (fun i j => cone hR (a j i) (b i j))
  choose t ht using (fun i => finite_join hR (u i) Finset.univ)
  have mem (i z) : R z (t i) ↔ ∃ j, R (a j i) z ∨ z = b i j := by
    simp only [ht,Finset.mem_univ,true_and,hu]
  have readA (i r s) : ¬ R (a r s) (t i) := by
    rw [mem]
    rintro ⟨j,hj|hj⟩
    · exact none _ _ hj
    · have he := inj hj
      omega
  have readB (i r s) : R (b r s) (t i) ↔ r = i := by
    rw [mem]
    constructor
    · rintro ⟨j,hj|hj⟩
      · exact (none _ _ hj).elim
      · have he := inj hj
        exact (eq_code.mp (show code r s = code i j by omega)).1
    · rintro rfl; exact ⟨s,Or.inr rfl⟩
  refine ⟨t,fun G => ?_⟩
  obtain ⟨n,g,values⟩ := bits_at G
  obtain ⟨F,ord,fix,out,rd⟩ := act hR p c inj same g n
  have away (i : Fin k) (j : ℕ) : F (t i) ≠ c j := by
    have far (l) : V ≠ c l := fun e => tiny l (e ▸ full V)
    have hv : R V (F (t i)) := (out V far _).mpr
      ((mem _ _).mpr ⟨i,Or.inl (full _)⟩)
    exact fun e => tiny j (e ▸ hv)
  have addr (r s i : Fin k) : R (a r s) (F (t i)) ↔ G r s = true ∧ r = i := by
    obtain ⟨lt,val⟩ := values r s
    unfold a
    rw [rd,val]
    cases G r s <;> simp only [lt,true_and,Bool.false_eq_true, if_true, if_false, false_and]
    · exact iff_false_intro (readA i r s)
    · exact readB i r s
  refine ⟨F,ord,fix,fun i j => ?_⟩
  rw [out _ (away i),mem]
  constructor
  · rintro ⟨r,hr|hr⟩
    · obtain ⟨yes,rfl⟩ := (addr r j i).mp hr
      exact yes
    · exact (away i _ hr).elim
  · intro yes
    exact ⟨i,Or.inl ((addr i j i).mpr ⟨yes,rfl⟩)⟩

end Hidden
