import SixFrame
/-!
On the fundamental SU(2) torus of Shabir, Gunara and Faizal,
revision 146. Reuse their paths, metric, sign action and shift law.
The six routes have distinct charge triples even on nonflat fields.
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

def route : Fin 6 → C(X,G) :=
  ![1,loop 0,loop 1,loop 2,loop 0 * loop 1,loop 0 * loop 2]

def comparePath (i j : Fin 6) : C(X,G) := route i * (route j)⁻¹
def signal (i j : Fin 6) : C(X,ℂ) := test (comparePath i j)

def spin (x : G) : V := π₂ x v₀

theorem spin_unit (x : G) : ‖spin x‖ = 1 := by
  unfold spin
  rw [(π₂ x).norm_map]
  exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one _

theorem spin_overlap (x y : G) : inner ℝ (spin x) (spin y) = f (x*y⁻¹) := by
  have h : ‖spin x-spin y‖^2 = 2*(1-f (x*y⁻¹)) := by
    rw [f_cost]
    exact column x y
  rw [norm_sub_sq_real,spin_unit,spin_unit] at h
  linarith

theorem measured (x : X) (i j : Fin 6) :
    ‖signal i j x‖^2 = (inner ℝ (spin (route i x)) (spin (route j x)))^2 := by
  rw [spin_overlap]
  change ‖(↑(f (route i x * (route j x)⁻¹)) : ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem pick [NeZero N] (ρ : Measure X) [IsProbabilityMeasure ρ] :
    ∃ i j : Fin 6, i ≠ j ∧ 1/10 ≤ ∫ x, ‖signal i j x‖^2 ∂ρ := by
  have dim : finrank ℝ V = 4 := by
    rw [finrank_real_of_complex,finrank_euclideanSpace,Fintype.card_fin]
  apply SixFrame.pick ρ (fun i j x => ‖signal i j x‖^2)
  · exact fun i j => ((signal i j).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro x
    simp_rw [measured]
    exact SixFrame.frame dim (fun i => spin (route i x)) (fun i => spin_unit _)
  · intro i x
    rw [measured,real_inner_self_eq_norm_sq,spin_unit]
    norm_num

theorem transform (i : Fin 6) (g : Torus3 N → G) (u : X) :
    route i (gAct g u) = g 0 * route i u * (g 0)⁻¹ := by
  have l (k : Fin 3) : loop k (gAct g u) = g 0 * loop k u * (g 0)⁻¹ := by
    rw [loop_line,loop_line,line_gauge,(rays (N := N) k).2]
  fin_cases i <;> simp [route,l,mul_assoc]

theorem invariant (i j : Fin 6) (g : Torus3 N → G) (u : X) :
    signal i j (gAct g u) = signal i j u := by
  have e : comparePath i j (gAct g u) = g 0 * comparePath i j u * (g 0)⁻¹ := by
    simp [comparePath,transform,mul_assoc]
  change (↑(f (comparePath i j (gAct g u))) : ℂ) = ↑(f (comparePath i j u))
  rw [e,f_cycle,inv_mul_cancel_left]

def bit (i : Fin 6) (k : Fin 3) : Bool :=
  (![false,decide (k = 0),decide (k = 1),decide (k = 2),decide (k ≠ 2),decide (k ≠ 1)] :
    Fin 6 → Bool) i

theorem distinct : ∀ i j : Fin 6, i ≠ j → ∃ k : Fin 3, bit i k ≠ bit j k := by decide

variable [NeZero N]

theorem seam (i : Fin 6) (k : Fin 3) (u : X) :
    route i (shift k 0 Z u) = if bit i k then Z * route i u else route i u := by
  have l (j : Fin 3) : loop j (shift k 0 Z u) =
      if k = j then Z * loop j u else loop j u := by
    by_cases e : k = j
    · subst j
      rw [ite_eq_left rfl,loop_line,loop_line,line_charge k Z u N (NeZero.pos N) le_rfl]
    rw [ite_eq_right e,loop_line,loop_line]
    suffices d : ∀ n, line j (shift k 0 Z u) n = line j u n from d N
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [line,line,ih]
      simp [shift,mask,Ne.symm e]
  have c (g : G) : g * Z = Z * g := Subgroup.mem_center_iff.mp
    (z_central (by decide : 0 < 1)) g
  have b (x y : G) : x * (Z*y) = Z*(x*y) := by rw [← mul_assoc,c,mul_assoc]
  fin_cases i <;> simp [-pow_one,route,l] <;> fin_cases k <;> simp [-pow_one,bit,mul_assoc,b]

omit [NeZero N] in
theorem exchange (i j : Fin 6) (u : X) : signal i j u = signal j i u := by
  change (↑(f (route i u * (route j u)⁻¹)) : ℂ) = ↑(f (route j u * (route i u)⁻¹))
  rw [← spin_overlap,← spin_overlap,real_inner_comm]

theorem odd (i j : Fin 6) (ne : i ≠ j) :
    ∃ k : Fin 3, ∀ u : X, signal i j (shift k 0 Z u) = -signal i j u := by
  obtain ⟨k,h⟩ := distinct i j ne
  have d (a b : Fin 6) (u : X) (ha : bit a k = true) (hb : bit b k = false) :
      signal a b (shift k 0 Z u) = -signal a b u := by
    change (↑(f (route a (shift k 0 Z u) * (route b (shift k 0 Z u))⁻¹)) : ℂ) = -↑(f (route a u * (route b u)⁻¹))
    rw [seam,seam,ha,hb]
    simp only [↓reduceIte,Bool.false_eq_true,mul_assoc,f_flip (by decide : 0 < 1),
      Complex.ofReal_neg]
  refine ⟨k,fun u => ?_⟩
  cases hi : bit i k <;> cases hj : bit j k
  · exact False.elim (h (hi.trans hj.symm))
  · rw [exchange i j,exchange i j u]
    exact d j i u hj hi
  · exact d i j u hi hj
  · exact False.elim (h (hi.trans hj.symm))

#print axioms spin_unit
#print axioms spin_overlap
#print axioms measured
#print axioms pick
#print axioms transform
#print axioms invariant
#print axioms distinct
#print axioms seam
#print axioms exchange
#print axioms odd
end SixRoutes

