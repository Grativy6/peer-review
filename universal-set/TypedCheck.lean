import ConNF.Model.Result

/- The converse template constrains only ordered-pair probes. Show the
   precise difference from asking for a unique witness. The theorem does
   not change the Hailperin axiom used by the source. -/
open ConNF ConNF.TSet

namespace TypedCheck
universe u

theorem two [Params.{u}] {α β γ δ : Λ}
    (hb : (β : TypeIndex) < α) (hg : (γ : TypeIndex) < β) (hd : (δ : TypeIndex) < γ) :
    ∃ x y : TSet α, x ≠ y ∧
      (∀ a b : TSet δ, op hg hd a b ∈[hb] x ↔ op hg hd b a ∈[hb] x) ∧
      (∀ a b : TSet δ, op hg hd a b ∈[hb] y ↔ op hg hd b a ∈[hb] x) := by
  let w := cardinalOne hg hd
  let e := ConNF.inter hg w (ConNF.compl hg w)
  let y := ConNF.singleton hb e
  let x := ConNF.inter hb y (ConNF.compl hb y)
  have none (v : TSet γ) : ¬ v ∈[hg] e := by
    simp only [e,ConNF.mem_inter_iff,mem_compl_iff]
    exact fun h => h.2 h.1
  have nil (v : TSet β) : ¬ v ∈[hb] x := by
    simp only [x,ConNF.mem_inter_iff,mem_compl_iff]
    exact fun h => h.2 h.1
  have noPair (a b : TSet δ) : ¬ op hg hd a b ∈[hb] y := by
    intro member
    have eq := (mem_singleton_iff hb e _).mp member
    apply none (ConNF.singleton hd a)
    rw [← eq, op_def]
    exact (ConNF.mem_up_iff _ _ _ _).mpr (Or.inl rfl)
  refine ⟨x,y,?_,fun a b => by simp [nil], fun a b => by simp [noPair,nil]⟩
  intro eq
  have yes : e ∈[hb] y := (mem_singleton_iff hb e e).mpr rfl
  exact nil e (eq.symm ▸ yes)

/-- Realize the check in the actual minimal hierarchy. Insist that even
    the bottom sort used for pair probes has an inhabitant. -/
theorem instantiated :
    letI : Params.{0} := Params.minimal
    ∃ α β γ δ : Λ, ∃ hb : (β : TypeIndex) < α, ∃ hg : (γ : TypeIndex) < β,
      ∃ hd : (δ : TypeIndex) < γ, Nonempty (TSet δ) ∧
      ∃ x y : TSet α, x ≠ y ∧
        (∀ a b : TSet δ, op hg hd a b ∈[hb] x ↔ op hg hd b a ∈[hb] x) ∧
        (∀ a b : TSet δ, op hg hd a b ∈[hb] y ↔ op hg hd b a ∈[hb] x) := by
  let : Params.{0} := Params.minimal
  obtain ⟨ζ⟩ := (inferInstance : Nonempty Λ)
  obtain ⟨ε,hε⟩ := exists_gt ζ
  obtain ⟨δ,hδ⟩ := exists_gt ε
  obtain ⟨γ,hγ⟩ := exists_gt δ
  obtain ⟨β,hβ⟩ := exists_gt γ
  obtain ⟨α,hα⟩ := exists_gt β
  exact ⟨α,β,γ,δ,WithBot.coe_lt_coe.mpr hα,WithBot.coe_lt_coe.mpr hβ,
    WithBot.coe_lt_coe.mpr hγ, ⟨cardinalOne (WithBot.coe_lt_coe.mpr hδ)
      (WithBot.coe_lt_coe.mpr hε)⟩, two _ _ _⟩

#print axioms TypedCheck.instantiated

#print axioms TypedCheck.two
#print axioms ConNF.ext
#print axioms ConNF.mem_inter_iff
#print axioms ConNF.mem_compl_iff
#print axioms ConNF.mem_up_iff
#print axioms ConNF.singletonImage'_spec
#print axioms ConNF.insertion2'_spec
#print axioms ConNF.insertion3'_spec
#print axioms ConNF.mem_vCross_iff
#print axioms ConNF.mem_typeLower_iff
#print axioms ConNF.converse'_spec
#print axioms ConNF.mem_cardinalOne_iff
#print axioms ConNF.subset'_spec
end TypedCheck
