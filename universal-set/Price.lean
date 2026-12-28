import Window

/- A decoder receives the *whole* inclusion table, the membership diagram
   of the protected tuple, and b extra bits of its choosing. -/
open SameUniverse Boffa.MembershipLanguage
namespace Hidden
universe u
variable {M : Type u} {R : M → M → Prop} {m n : ℕ}

def Diagram (R : M → M → Prop) (p : Fin m → M) := fun i j => R (p i) (p j)

def CanRead (p : Fin m → M) (R : M → M → Prop) (t : Fin n → M) (b : ℕ) : Prop :=
  ∃ (tag : (M → M → Prop) → (Fin b → Bool))
    (read : (M → M → Prop) → (Fin m → Fin m → Prop) → (Fin b → Bool) → Fin n → Fin n → Bool),
    ∀ S, Keeps p R S → ∀ i j,
      read (Subset S) (Diagram S p) (tag S) i j = true ↔ S (t i) (t j)

theorem sharp (h : Scheme R) (p : Fin m → M) (n : ℕ) :
    ∃ t : Fin n → M, Function.Injective t ∧ (∀ i j, t i ≠ p j) ∧
      (∀ i j, Subset R (t i) (t j) ↔ i=j) ∧
      CanRead p R t (n*n) ∧ ∀ b, CanRead p R t b → n*n ≤ b := by
  classical
  obtain ⟨t,inj,away,witness⟩ := window h p n
  refine ⟨t,inj,away,?_,?_,?_⟩
  · obtain ⟨S,keep,diag⟩ := witness (fun i j => decide (i=j))
    intro i j
    constructor
    · intro hsub
      have s := (keep.2.2.1 _ _).mpr hsub
      have mem := s _ ((diag i i).mpr (by simp))
      simpa using (diag i j).mp mem
    · rintro rfl z hz
      exact hz
  · obtain ⟨e⟩ := attainable n
    refine ⟨fun S => e (fun i j => decide (S (t i) (t j))),fun _ _ => e.symm,?_⟩
    intro S _ i j
    simp
  · rintro b ⟨tag,read,ok⟩
    choose world hw hg using witness
    refine price (fun G => tag (world G)) (read (Subset R) (Diagram R p)) ?_
    intro G
    have sub : Subset (world G) = Subset R :=
      funext fun x => funext fun y => propext ((hw G).2.2.1 x y)
    have facts : Diagram (world G) p = Diagram R p :=
      funext fun i => funext fun j => propext ((hw G).2.2.2 i j)
    funext i j
    have test := (ok _ (hw G) i j).trans (hg G i j)
    rw [sub,facts] at test
    exact Bool.eq_iff_iff.mpr test

theorem seventeen : ∃ R : ℕ → ℕ → Prop, Scheme R ∧
    ∀ (m : ℕ) (p : Fin m → ℕ), ∃ t : Fin 17 → ℕ,
      Function.Injective t ∧ (∀ i j, t i ≠ p j) ∧
      (∀ i j, Subset R (t i) (t j) ↔ i=j) ∧
      CanRead p R t 289 ∧ ∀ b, CanRead p R t b → 289 ≤ b := by
  obtain ⟨R,h,_⟩ := countable_witness
  exact ⟨R,h,fun _ p => sharp h p 17⟩

#print axioms Hidden.sharp
#print axioms Hidden.seventeen

end Hidden
