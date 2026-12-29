import SixRoutes

/-!
Extend the distance comparison of Winding146.cost to two arbitrary
routes from the six. Each uses at most two straight winding lines.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Module Filter YM.Blocking YM.Wilson YM.Wilson.TorusProbe
  YM.Wilson.CenterSeam YM.Flux YM.Spin130 YM.OperatorForm YM.PhysicalTime YM.Wind146
open scoped InnerProductSpace ComplexOrder Classical ProbabilityTheory
namespace SixRoutes
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
local notation "G" => SU 2
local notation "V" => EuclideanSpace ℂ (Fin 2)
local notation "v₀" => EuclideanSpace.basisFun (Fin 2) ℂ (0 : Fin 2)
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)
local notation "W" => wilsonTerm π₂
variable {N : ℕ}
local notation "X" => TorusEdges N → G
local notation "Z" => z 1 ^ 1
local notation "gAct" => gaugeAction (Prod.fst : TorusEdges N → Torus3 N) (endPoint torusShift)

variable [NeZero N]
theorem travel (Q : Measure (X × X)) [IsFiniteMeasure Q] {ε : ℝ} (hε : 0 ≤ ε)
    (bd : ∀ e, (∫ v, W (v.1 e * (v.2 e)⁻¹) ∂Q) ≤ 3*ε) (i : Fin 6) :
    delta Q ((route i).comp p₁) ((route i).comp p₂) ≤ 2*N*Real.sqrt (6*ε) := by
  have lineBound (k : Fin 3) : delta Q ((loop k).comp p₁) ((loop k).comp p₂) ≤
      N * Real.sqrt (6*ε) := by
    unfold loop
    rw [← pull_chain,← pull_chain]
    apply telescope
    intro j
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [delta_sq,Real.sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_left (bd (ray k j + 0,k)) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by linarith)
  have n : 0 ≤ (N:ℝ) * Real.sqrt (6*ε) := by positivity
  have one (k : Fin 3) : delta Q ((loop k).comp p₁) ((loop k).comp p₂) ≤
      2*N*Real.sqrt (6*ε) := (lineBound k).trans (by linarith)
  have two (k : Fin 3) : delta Q ((loop 0 * loop k).comp p₁) ((loop 0 * loop k).comp p₂) ≤
      2*N*Real.sqrt (6*ε) :=
    (pair Q ((loop 0).comp p₁) ((loop 0).comp p₂) ((loop k).comp p₁)
      ((loop k).comp p₂)).trans ((add_le_add (lineBound 0) (lineBound k)).trans_eq (by ring))
  fin_cases i
  · change delta Q (1 : C(X × X,G)) 1 ≤ _
    rw [delta,sub_self,norm_zero]
    positivity
  · exact one 0
  · exact one 1
  · exact one 2
  · exact two 1
  · exact two 2

theorem invert (Q : Measure (X × X)) [IsFiniteMeasure Q] (p q : C(X × X,G)) :
    delta Q p⁻¹ q⁻¹ = delta Q p q := by
  have e := (YM.Wind146.left Q p p⁻¹ q⁻¹).symm.trans
    (YM.Wind146.right Q (p*p⁻¹) (p*q⁻¹) q).symm
  rw [mul_inv_cancel,one_mul,inv_mul_cancel_right] at e
  exact e.trans (norm_sub_rev _ _)

theorem energy (Q : Measure (X × X)) [IsFiniteMeasure Q] {ε : ℝ} (hε : 0 ≤ ε)
    (bd : ∀ e, (∫ v, W (v.1 e * (v.2 e)⁻¹) ∂Q) ≤ 3*ε) (i j : Fin 6) :
    (∫ v, ‖signal i j v.1 - signal i j v.2‖^2 ∂Q) ≤ 96*(N:ℝ)^2*ε := by
  let u := comparePath (N:=N) i j
  have length : delta Q (u.comp p₁) (u.comp p₂) ≤ 4*(N:ℝ)*Real.sqrt (6*ε) := by
    have h := pair Q ((route i).comp p₁) ((route i).comp p₂)
      ((route j).comp p₁)⁻¹ ((route j).comp p₂)⁻¹
    rw [invert] at h
    exact h.trans ((add_le_add (travel Q hε bd i) (travel Q hε bd j)).trans_eq (by ring))
  have a := pow_le_pow_left₀ (show 0 ≤ delta Q (u.comp p₁) (u.comp p₂) from
    norm_nonneg _) length 2
  rw [delta_sq,mul_pow,Real.sq_sqrt (by positivity),← integral_const_mul] at a
  have l := (signal (N:=N) i j).continuous
  have w : Continuous (fun v : X × X => 2 * W (u v.1 * (u v.2)⁻¹)) :=
    continuous_const.mul (wc.comp ((u.continuous.comp continuous_fst).mul
      (u.continuous.comp continuous_snd).inv))
  have e : Continuous (fun v : X × X => ‖signal i j v.1 - signal i j v.2‖^2) :=
    ((l.comp continuous_fst).sub (l.comp continuous_snd)).norm.pow 2
  have p : (∫ v, ‖signal i j v.1 - signal i j v.2‖^2 ∂Q) ≤
      ∫ v, 2* W (u v.1*(u v.2)⁻¹) ∂Q :=
    integral_mono (e.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun v => lip (u v.1) (u v.2))
  exact p.trans (a.trans_eq (by ring))

#print axioms travel
#print axioms invert
#print axioms energy
end SixRoutes

