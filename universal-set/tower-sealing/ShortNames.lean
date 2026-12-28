import Names

/- Conditional low-name argument. The forcing predicate is a parameter.
No theorem here postulates a generic extension as an axiom. -/
namespace TowerReview
open ZFSet
universe u
abbrev Codes := Set ZFSet.{u}
variable {M P G : Codes.{u}} {κ : Ordinal.{u}}

/-- M is the allowed name domain, P the forcing, G the chosen filter.
Pool β is intended to be the internal N_{β+1}. The formation field
requires collecting precisely the indicated pairs, not a name with a
prescribed value. The truth field is atomic forcing for membership. -/
structure SmallSide (M P G : Codes.{u}) (κ : Ordinal.{u})
    (pool : Ordinal.{u} → Codes.{u}) (forces : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) : Prop where
  sub : G ⊆ P
  hereditary : ∀ t ∈ M, ∀ s p, pair s p ∈ t → s ∈ M
  bounded : ∀ β < κ, ∀ t ∈ pool β, t ∈ M ∧ rank t < κ
  truth : ∀ s ∈ M, ∀ t ∈ M, val G s ∈ val G t ↔ ∃ p ∈ G, forces p s t
  form : ∀ β < κ, ∀ t ∈ M, ∃ r ∈ pool β, ∀ s p, pair s p ∈ r ↔
    (∃ γ < β, s ∈ pool γ) ∧ p ∈ P ∧ forces p s t

variable {pool : Ordinal.{u} → Codes.{u}}
  {forces : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}

theorem recode (h : SmallSide M P G κ pool forces)
    (t : ZFSet.{u}) (ht : t ∈ M) (low : rank (val G t) < κ) :
    ∃ r ∈ pool (rank (val G t)), val G r = val G t := by
  obtain ⟨r,hr,rule⟩ := h.form _ low t ht
  refine ⟨r,hr,ZFSet.ext ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨s,p,hp,member,rfl⟩ := (mem_val G).mp hx
    obtain ⟨⟨γ,lt,hs⟩,_,truth⟩ := (rule s p).mp member
    have sm := (h.bounded γ (lt_trans lt low) s hs).1
    exact (h.truth s sm t ht).mpr ⟨p,hp,truth⟩
  · intro hx
    obtain ⟨a,p,_,member,rfl⟩ := (mem_val G).mp hx
    have lt := rank_lt_of_mem hx
    obtain ⟨s,hs,e⟩ := recode h a (h.hereditary t ht a p member) (lt_trans lt low)
    have sm := (h.bounded _ (lt_trans lt low) s hs).1
    have inside : val G s ∈ val G t := by rwa [e]
    obtain ⟨q,hq,force⟩ := (h.truth s sm t ht).mp inside
    have rp := (rule s q).mpr ⟨⟨_,lt,hs⟩,h.sub hq,force⟩
    exact (mem_val G).mpr ⟨s,q,hq,rp,e⟩
termination_by rank (val G t)
decreasing_by exact lt

theorem short_name_iff (h : SmallSide M P G κ pool forces) (x : ZFSet.{u}) :
    ((∃ t ∈ M, val G t = x) ∧ rank x < κ) ↔
    ∃ t ∈ M, rank t < κ ∧ val G t = x := by
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,low⟩
    obtain ⟨r,hr,eq⟩ := recode h t ht low
    obtain ⟨mr,small⟩ := h.bounded _ low _ hr
    exact ⟨r,mr,small,eq⟩
  · rintro ⟨t,ht,low,rfl⟩
    exact ⟨⟨t,ht,rfl⟩,lt_of_le_of_lt (rank_value G t) low⟩

/-- Compare values to a transitive target via closure under G-evaluation.
There is deliberately no rank hypothesis on the target's own forcing. -/
theorem one_sided (h : SmallSide M P G κ pool forces)
    (W : Codes.{u}) (has_names : ∀ t ∈ M, rank t < κ → t ∈ W)
    (closed : ∀ s ∈ W, val G s ∈ W)
    (x : ZFSet.{u}) (named : ∃ t ∈ M, val G t = x) (low : rank x < κ) :
    x ∈ W ∧ rank x < κ := by
  obtain ⟨s,hs,small,rfl⟩ := (short_name_iff h x).mp ⟨named,low⟩
  exact ⟨closed s (has_names s hs small),low⟩

end TowerReview
#print axioms TowerReview.recode
#print axioms TowerReview.short_name_iff
#print axioms TowerReview.one_sided
