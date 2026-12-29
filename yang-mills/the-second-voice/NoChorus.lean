import PhaseLine
import ThreeClocks
/-! A nonzero clock frequency cannot be a normalizable time-translation
eigenstate under the stated boost conjugacies on a separable space. -/
open Filter YM.PhysicalTime YM.OperatorForm YM.RealTime YM.Ordered YM.Reflection YM.Joint
open scoped InnerProductSpace Topology
noncomputable section
namespace SecondVoice
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (U : R4 → H ≃ₗᵢ[ℂ] H)
    (add : ∀ a b x, U (a+b) x = U a (U b x))

theorem near_phase (a : R4) {p : ℂ} (unit : ‖p‖=1) {x y : H}
    (atY : U a y = p • y) :
    ‖U a x - p • x‖ ≤ 2*dist x y := by
  rw [← dist_eq_norm]
  apply (dist_triangle _ (U a y) _).trans
  rw [(U a).isometry.dist_eq,atY,dist_eq_norm (p • y),← smul_sub,norm_smul,unit,
    one_mul,← dist_eq_norm,dist_comm y x,two_mul]

include add in
theorem add_error (a b : R4) (p q : ℂ) (unit : ‖q‖=1) (x : H) :
    ‖U (a+b) x - (p*q) • x‖ ≤ ‖U a x-p • x‖ + ‖U b x-q • x‖ := by
  rw [add]
  rw [← sub_add_sub_cancel _ (U a (q • x)) _]
  apply (norm_add_le _ _).trans
  rw [← map_sub,(U a).norm_map,map_smul,mul_comm p q,mul_smul,← smul_sub,
    norm_smul,unit,one_mul,add_comm]

include add in
theorem incompatible {a b c : R4} {p q r : ℂ} {x y z : H}
    (eq : a+b+c=0) (sgn : p*q*r = -1) (nq : ‖q‖=1) (nr : ‖r‖=1)
    (ax : U a x = p • x) (by' : U b y = q • y) (cz : U c z = r • z) :
    ‖x‖ ≤ dist x y + dist x z := by
  have zero : U 0 x = x := (U 0).injective (by rw [← add,zero_add])
  have h := add_error U add (a+b) c (p*q) r nr x
  have k := add_error U add a b p q nq x
  rw [ax,sub_self,norm_zero] at k
  rw [eq,zero,sgn,neg_smul,one_smul,sub_neg_eq_add,← two_smul ℂ,norm_smul,
    Complex.norm_ofNat] at h
  linarith only [h,k,near_phase U b nq (x:=x) by',near_phase U c nr (x:=x) cz]

include add in
theorem no_chorus [TopologicalSpace.SeparableSpace H] {m : ℝ} (hm : 0 < m)
    (boost : Boosts U) {x : H} (nx : x ≠ 0)
    (run : ∀ t : ℝ, U (timeVector t) x = phase t m • x) : False := by
  have each (a : ℝ) : ∃ y : H, ‖y‖=‖x‖ ∧ ∀ s : ℝ,
      U (s • ray (Real.exp a)) y = phase (s*(2*Real.exp a)) m • y := by
    obtain ⟨v0,vs,eq⟩ := boost_ray (Real.exp_pos a)
    obtain ⟨W,w⟩ := boost _ v0 vs
    refine ⟨W.symm x,W.symm.norm_map _,fun t => W.injective ?_⟩
    rw [← eq,smul_smul,w,map_smul,W.apply_symm_apply,run]
  choose f size along using each
  have p := norm_pos_iff.mpr nx
  obtain ⟨a,b,c,ab,bc,ca,u,v⟩ := three_close f (show 0 < ‖x‖/3 by positivity)
  obtain ⟨r,s,t,h,g⟩ := triangle (Real.exp_injective.ne ab)
    (Real.exp_injective.ne bc) (Real.exp_injective.ne ca) hm
  have k := incompatible U add h g (phase_norm _ _) (phase_norm _ _)
    (along a r) (along b s) (along c t)
  rw [size] at k
  linarith only [u,v,k,p]

#print axioms near_phase
#print axioms add_error
#print axioms incompatible
#print axioms no_chorus
end SecondVoice
