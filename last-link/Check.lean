import LastLink

open LastLink
open scoped InnerProductSpace

-- A separate client for the actual normalized comparison.
example :
    let T := shift (1/2) (1/2)
    ‖T‖ = 1 ∧ ‖T^2‖ = 1 ∧
    (‖T‖^2)⁻¹ * reach T ((T^2 : Op) (e 0)) (e 3) 0 < reach T (e 0) (e 3) 2 := by
  have pos : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨a,b,_,u,v⟩ := comparison pos le_rfl (by norm_num)
  exact ⟨a,b,by rw [u,v];norm_num⟩

example (p : Polynomial ℂ) :
    ⟪Polynomial.aeval (shift (1/2) (1/2)) p (e 0), e 3⟫_ℂ =
    ⟪Polynomial.aeval (shift (1/2) 1) p (e 0), e 3⟫_ℂ :=
  indistinguishable _ _ _ _

#print axioms LastLink.forward
#print axioms LastLink.rescaling
#print axioms LastLink.comparison
#print axioms LastLink.no_constant
#print axioms LastLink.indistinguishable
#print axioms LastLink.concrete
