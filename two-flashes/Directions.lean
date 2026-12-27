import Motion
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
The apparatus sees each energy separately, with a known frame velocity,
but receives no ray directions or body velocity. The two histories
differ only by reflecting the second momentum across a hyperplane.
-/
noncomputable section
open scoped RealInnerProductSpace
open Submodule Module
namespace Flashes

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {e E : ℝ}

theorem orthogonal_square (u w : V) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huv : ⟪w,u⟫ = 0) (s t : ℝ) :
    ⟪s • u + t • w,s • u + t • w⟫ = s^2 + t^2 := by
  have h' : ⟪u,w⟫ = 0 := (real_inner_comm w u).trans huv
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,hu,hw,mul_one,sq_abs,huv,h']
  ring

variable [FiniteDimensional ℝ V]

/-- The light energies e and final body energy E are fixed. Hide any
kinematically allowed positive final mass against a no-recoil control. -/
theorem hidden_pair (U : Set V) (dim : 2 ≤ finrank ℝ V) (miss : span ℝ U ≠ ⊤)
    (he : 0 < e) (hE : 0 < E) (m : ℝ) (hm : 0 < m)
    (upper : m ≤ E) (budget : E^2-m^2 ≤ (2*e)^2) :
    ∃ X Y : Event V e E, X.m = E ∧ Y.m = m ∧ X.p = Y.p ∧ X.p+X.q = 0 ∧
      (∀ b ∈ U, read b X = read b Y ∧ body b X = body b Y) ∧
      (∀ b ∈ U, (read b X).1 + (read b X).2 = gamma b * (2*e)) := by
  obtain ⟨w,hw,blind⟩ := invisible U miss
  obtain ⟨u,hu,huv⟩ := room_for_rays dim w hw
  let t := Real.sqrt ((E^2-m^2)/4)
  let s := Real.sqrt (e^2-t^2)
  have ht : t^2 = (E^2-m^2)/4 := Real.sq_sqrt (by nlinarith)
  have hs : s^2 = e^2-t^2 := Real.sq_sqrt (by linarith)
  let p := s • u + t • w
  let q := (-s) • u + t • w
  have hp : ⟪p,p⟫ = e^2 := by
    rw [orthogonal_square u w hu hw huv s t]; linarith
  have hq : ⟪q,q⟫ = e^2 := by
    rw [orthogonal_square u w hu hw huv (-s) t]; nlinarith
  have total : p + q = (2*t) • w := by unfold p q; module
  have shell : m^2 + ⟪p+q,p+q⟫ = E^2 := by
    rw [total,real_inner_self_eq_norm_sq,norm_smul,hw,mul_one,Real.norm_eq_abs,sq_abs]
    linarith
  let X : Event V e E := ⟨p,-p,E,he,hE,hE,hp,
    by rw [inner_neg_left, inner_neg_right, neg_neg, hp],by simp⟩
  let Y : Event V e E := ⟨p,q,m,he,hE,hm,hp,hq,shell⟩
  refine ⟨X,Y,rfl,rfl,rfl,add_neg_cancel p,?_,?_⟩
  · intro b hb
    have hsum : ⟪b,p⟫ + ⟪b,q⟫ = 0 := by
      rw [← inner_add_right,total,real_inner_smul_right,blind b hb,mul_zero]
    have hr : read b X = read b Y := by
      change (energy b e p,energy b e (-p)) = (energy b e p,energy b e q)
      have heq : energy b e (-p) = energy b e q := by
        rw [energy,energy,inner_neg_right,show -⟪b,p⟫ = ⟪b,q⟫ by linarith]
      rw [heq]
    refine ⟨hr,?_⟩
    have hx := energy_sum b X
    rw [hr] at hx
    linarith [energy_sum b Y]
  · intro b _
    change energy b e p + energy b e (-p) = _
    rw [energy,energy,inner_neg_right]; ring

theorem mass_iff_span (U : Set V) (dim : 2 ≤ finrank ℝ V) (valid : ∀ b ∈ U, ‖b‖ < 1)
    (he : 0 < e) (hE : 0 < E) :
    Identifies U e E ↔ span ℝ U = ⊤ := by
  refine ⟨?_, span_suffices U valid⟩
  intro determines
  by_contra miss
  let h := min (E/2) (e^2/E)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hsmall : h ≤ E/2 := min_le_left _ _
  have hm : 0 < E-h := by linarith
  have hbound : h*E ≤ e^2 := (le_div_iff₀ hE).mp (min_le_right _ _)
  have budget : E^2-(E-h)^2 ≤ (2*e)^2 := by nlinarith [sq_nonneg h]
  obtain ⟨X,Y,hx,hy,_,_,same,_⟩ := hidden_pair U dim miss he hE (E-h) hm
    (by linarith) budget
  have heq := determines X Y (fun b hb => (same b hb).1)
  linarith

/-- Even the totals alone suffice at full span. -/
theorem totals_iff_span (U : Set V) (dim : 2 ≤ finrank ℝ V) (valid : ∀ b ∈ U, ‖b‖ < 1)
    (he : 0 < e) (hE : 0 < E) :
    (∀ X Y : Event V e E, (∀ b ∈ U, (read b X).1 + (read b X).2 =
      (read b Y).1 + (read b Y).2) → X.m = Y.m) ↔ span ℝ U = ⊤ := by
  constructor
  · intro knows
    apply (mass_iff_span U dim valid he hE).mp
    intro X Y same
    exact knows X Y (fun b hb => by rw [same b hb])
  · intro full X Y h
    have eq : -(X.p + X.q) = -(Y.p + Y.q) := by
      apply from_span U full
      intro b hb
      apply (same_energy_iff b (valid b hb) E _ _).mp
      change body b X = body b Y
      linarith [energy_sum b X,energy_sum b Y,h b hb]
    have hx := X.shell
    rw [neg_inj.mp eq] at hx
    nlinarith [Y.shell,X.mp,Y.mp]

/-- At least dim V independent scalar projections are needed. -/
theorem observer_bound {ι : Type} [Fintype ι] (v : ι → V)
    (dim : 2 ≤ finrank ℝ V) (valid : ∀ i, ‖v i‖ < 1) (he : 0 < e) (hE : 0 < E)
    (h : Identifies (Set.range v) e E) : finrank ℝ V ≤ Fintype.card ι := by
  have full := (mass_iff_span _ dim (by rintro _ ⟨i,rfl⟩; exact valid i) he hE).mp h
  have hcard := finrank_range_le_card (R := ℝ) v
  change finrank ℝ (span ℝ (Set.range v)) ≤ Fintype.card ι at hcard
  rw [full,finrank_top] at hcard
  exact hcard

/-- The sum-only instrument can produce a single fixed list of totals
for every allowed final mass in this example. -/
theorem any_mass (U : Set V) (dim : 2 ≤ finrank ℝ V) (miss : span ℝ U ≠ ⊤)
    (m : ℝ) (lo : 0 < m) (hi : m ≤ 10) :
    ∃ Y : Event V 5 10, Y.m = m ∧ ∀ b ∈ U, (read b Y).1 + (read b Y).2 = gamma b * 10 := by
  obtain ⟨X,Y,_,hm,_,_,same,ht⟩ := hidden_pair U dim miss
    (show (0:ℝ)<5 by norm_num) (show (0:ℝ)<10 by norm_num) m lo hi (by nlinarith [sq_nonneg m])
  refine ⟨Y,hm,?_⟩
  intro b hb
  rw [← (same b hb).1,ht b hb]
  norm_num

#print axioms hidden_pair
#print axioms mass_iff_span
#print axioms totals_iff_span
#print axioms observer_bound
#print axioms any_mass
end Flashes
