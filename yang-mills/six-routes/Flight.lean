import Steady

/-!
Separate the geometric upper estimate from the actual mixing input.
The endpoint embeddings and velocity norm express stationarity.
The motion assumption concerns f alone and contains no price.
-/
open MeasureTheory Set Filter Real OneFunction
open scoped InnerProductSpace Topology
noncomputable section
namespace Refresh
variable {J K L : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

def avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : ℝ → E) :=
  ∫ t, G t ∂clock

structure Flight (H : J) (D : K) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] (s : ℝ) where
  x : J →ₗᵢ[ℝ] W
  y : J →ₗᵢ[ℝ] W
  velocity : ℝ → W
  integrable : Integrable velocity clock
  speed : ∀ t ∈ Ioo (0:ℝ) 1, ‖velocity t‖ ≤ ‖D‖
  path : y H - x H = s • avg velocity

variable {H : J} {D : K} {s : ℝ}

omit [CompleteSpace J] [InnerProductSpace ℝ K] [CompleteSpace K] in
theorem lip (p : Flight H D L s) (v : J) :
    ‖(p.y.toLinearMap - p.x.toLinearMap) v‖ ≤ 2*‖v‖ := by
  change ‖p.y v - p.x v‖ ≤ _
  simpa only [p.y.norm_map,p.x.norm_map,two_mul] using norm_sub_le (p.y v) (p.x v)

omit [CompleteSpace J] [InnerProductSpace ℝ K] [CompleteSpace K] in
theorem travel (p : Flight H D L s) {a β τ : ℝ}
    (ha : 0 < a) (hb : 0 < β) (limit : a*β*s^2 ≤ τ) :
    a*β*‖(p.y.toLinearMap - p.x.toLinearMap) H‖^2 ≤ τ*‖D‖^2 := by
  have h (t) (ht : t ∈ Ioo (0:ℝ) 1) : 2*‖p.velocity t‖^2 ≤ 2*‖D‖^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (p.speed t ht) 2) (by norm_num)
  have e := average_cost _ p.integrable _ (integrable_const _) h
  rw [integral_const,probReal_univ,one_smul] at e
  have small : ‖avg p.velocity‖^2 ≤ ‖D‖^2 :=
    le_of_mul_le_mul_left e (by norm_num : (0:ℝ) < 2)
  change a*β*‖p.y H - p.x H‖^2 ≤ _
  rw [p.path,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ a*β*s^2)).trans
    (mul_le_mul_of_nonneg_right limit (sq_nonneg _))

/-- OneFunction.Data before its last Poincaré hypothesis, together with
the bridge's single endpoint pairing and the conditional Jensen bound. -/
structure Record (N r y β : ℝ) (p : PairScale.Probe J K) (f : J) : Prop where
  mass : ‖f‖^2 = N
  last : 0 ≤ y
  endMoment : r^2 ≤ N*y
  coupling : 0 < β
  cont : ContinuousOn p.A (Icc 0 1)
  nn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ p.A t
  left : p.A 0=N
  right : p.A 1=y
  dissipation : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt p.A (-(p.E t/β)) t
  weight : Integrable (density p.A p.E r) clock
  gi : Integrable p.observable clock
  di : Integrable p.gradient clock
  norm : ‖p.sum‖^2 = 2*(N+r)
  mixed : ∀ t ∈ Ioo (0:ℝ) 1, inner ℝ p.sum (p.observable t) = 1
  gradient : ∀ t ∈ Ioo (0:ℝ) 1, 2*‖p.gradient t‖^2 ≤ density p.A p.E r t
  endpoint : ∀ t ∈ Ioo (0:ℝ) 1, inner ℝ f (p.observable t) = 1/2
  jensen : ∀ t ∈ Ioo (0:ℝ) 1, (p.A t+r)^2*‖p.observable t‖^2 ≤ p.A t

variable {N r y β : ℝ} {p : PairScale.Probe J K} {f : J}

omit [CompleteSpace K] in
theorem price (rec : Record N r y β p f) (hr : 0 < r)
    {a ε d τ : ℝ} (ha : 0 < a) (ht : 0 < τ) (he : 0 < ε)
    (ok : 2*ε < d) (late : N ≤ (1+ε^2)*r)
    (flight : Flight (avg p.observable) (avg p.gradient) L s)
    (limit : a*β*s^2 ≤ τ) (move : d*‖f‖ ≤ ‖flight.y f - flight.x f‖) :
    OneFunction.Data N r y β (factor d τ ε / (a*β)) p.A p.E p.sum p.observable p.gradient := by
  have mass : 0 < N := pos_of_mul_pos_left
    (lt_of_lt_of_le (sq_pos_of_pos hr) rec.endMoment) rec.last
  have hb := rec.coupling
  have b := sub_pos.mpr ok
  have c : 0 ≤ factor d τ ε / (a*β) := by unfold factor; positivity
  refine ⟨mass.le,rec.last,rec.endMoment,hb,c,rec.cont,rec.nn,rec.left,rec.right,
    rec.dissipation,rec.weight,rec.gi,rec.di,rec.norm,rec.mixed,rec.gradient,?_⟩
  obtain ⟨unit,bound⟩ := normalized f r hr p.A p.observable rec.gi rec.endpoint rec.jensen
  exact upper f (avg p.observable) _ rec.mass mass he.le ok ha hb late unit bound
    (lip flight) move (travel flight ha hb limit)

#print axioms lip
#print axioms travel
#print axioms price
end Refresh

