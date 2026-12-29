import ThreeClose
open Filter YM.PhysicalTime YM.OperatorForm YM.RealTime YM.Ordered YM.Reflection YM.Joint
open scoped InnerProductSpace Topology
noncomputable section
namespace SecondVoice
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H] (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
theorem clock_phase {y : H} {m : ℝ} (g : (y,(m:ℂ) • y) ∈ D.graph) (t : ℝ) :
    flow D sa t y = phase t m • y := by
  let _ := InnerProductSpace.rclikeToReal ℂ H
  obtain ⟨x,e,h⟩ := (LinearPMap.mem_graph_iff D).mp g
  change x.val = y at e
  change D x = (m:ℂ) • y at h
  subst y
  have deriv (s : ℝ) :
      HasDerivAt (fun u : ℝ => phase (-u) m • flow D sa u x.val) 0 s := by
    have v : HasDerivAt (fun u : ℝ => flow D sa u x.val)
        ((Complex.I*(m:ℂ)) • flow D sa s x.val) s := by
      rw [mul_smul]
      have b := (YM.LocalMatching.flow_derivative (flow_generator D sa) (action_add D sa) x s).2
      rw [h,map_smul] at b
      exact b
    have ph : HasDerivAt (fun u : ℝ => phase (-u) m)
        (phase (-s) m * (-(Complex.I*(m:ℂ)))) s := by
      unfold phase
      simpa using ((((hasDerivAt_id' s).neg.mul_const m).ofReal_comp.const_mul Complex.I).cexp)
    have a := ph.smul v
    have z : phase (-s) m • ((Complex.I * (m:ℂ)) • flow D sa s x.val) +
        (phase (-s) m * -(Complex.I*(m:ℂ))) • flow D sa s x.val = 0 := by
      rw [smul_smul,← add_smul,mul_neg,add_neg_cancel,zero_smul]
    rw [z] at a
    exact a
  have e := is_const_of_deriv_eq_zero (fun s => (deriv s).differentiableAt)
    (fun s => (deriv s).deriv) t 0
  change phase (-t) m • flow D sa t x.val = phase (-0) m • flow D sa 0 x.val at e
  rw [neg_zero,phase_zero,one_smul,flow_zero] at e
  have w := congrArg (fun v : H => phase t m • v) e
  simp only [smul_smul,← phase_add,add_neg_cancel,phase_zero,one_smul] at w
  exact w

#print axioms clock_phase
end SecondVoice
