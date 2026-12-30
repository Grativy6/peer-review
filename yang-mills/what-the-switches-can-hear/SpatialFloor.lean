import Threshold
import Moments
/-! Per-link changes are averaged over forbidden turns with the vacuum
weight inside. A single weighted fourth-moment budget covers all rows. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
namespace Pool
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

variable {i : ℕ × ℕ}

def base (p : Plan i (beta u i)) (a : Edge i × Bool) :=
  avg (p.turns a.1) (weight (wave B i))

def field (p : Plan i (beta u i)) (F : C(Config i,ℂ)) (a : Edge i × Bool) :=
  avg (p.turns a.1) (diff (wave B i) (AllAtOnce.turn a.1 (p.rot a.1))
    (fun x => if a.2 then (F x).re else (F x).im))

theorem avg_pos {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (s : Set X) {w : X → ℝ}
    (cw : Continuous w) (pw : ∀ x, 0 < w x) (x : X) : 0 < avg s w x := by
  let g := fun k : groupOf s => w (k.val⁻¹*x)
  have h : Continuous g := cw.comp (continuous_subtype_val.inv.mul continuous_const)
  have pos (k) : 0 < g k := pw _
  exact integral_pos_of_integrable_nonneg_ne_zero h (int (uniform s) h)
    (fun k => (pos k).le) (x:=1) (pos 1).ne'

theorem base_pos (p : Plan i (beta u i)) (a : Edge i × Bool) (x : Config i) :
    0 < base B p a x :=
  avg_pos _ (wc (wave B i)) (fun y => wpos _ y ((B.d (cell i)).pos y)) x

def energy (p : Plan i (beta u i)) (F : C(Config i,ℂ)) :=
  ∑ a, second (BothTurns.law i) (base B p a) (field B p F a)

def cost (p : Plan i (beta u i)) (F : C(Config i,ℂ)) :=
  ∑ a, fourth (BothTurns.law i) (base B p a) (field B p F a) /
    second (BothTurns.law i) (base B p a) (field B p F a)

theorem floor_of_moments (p : Plan i (beta u i)) (F : C(Config i,ℂ))
    {K : ℝ} (hk : 0 < K) (spread : cost B p F ≤ K * energy B p F) :
    energy B p F ≤ K * strength B i p F := by
  have c (a) : Continuous (field B p F a) := by
    apply smooth
    have cw := wc (wave B i)
    rcases a with ⟨j,b⟩
    cases b
    · exact cw.mul ((Complex.continuous_im.comp F.continuous).sub
        ((Complex.continuous_im.comp F.continuous).comp (continuous_const.mul continuous_id)))
    · exact cw.mul ((Complex.continuous_re.comp F.continuous).sub
        ((Complex.continuous_re.comp F.continuous).comp (continuous_const.mul continuous_id)))
  have e := pooled_budget (BothTurns.law i) (base B p) (field B p F)
    (fun a => smooth _ (wc _)) (base_pos B p) c hk spread
  have id : (∑ a, (∫ x, |field B p F a x| ∂BothTurns.law i)^2) = strength B i p F := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    rfl
  rw [id] at e
  exact e

variable (z : ℕ → ∀ i, series i)
def Rich (strict : Bool) (K : ℝ) (i : ℕ × ℕ) (j n : ℕ) (d : ℝ) :=
  ∃ v ∈ Submodule.span ℂ ({wait B i 1 (chosen B z i j),wait B i 1 (chosen B z i n)}: Set (series i)),
    v ≠ 0 ∧ ∃ (ψ : C(Config i,ℂ)) (p : Plan i (beta u i)),
      (strict = true → p.full) ∧ Represents B i v ψ ∧
        d*mesh A i*‖v‖^2 ≤ energy B p ψ ∧ cost B p ψ ≤ K * energy B p ψ

theorem sufficient {strict : Bool} {K d : ℝ} (hk : 0 < K)
    (h : Late (Rich B z strict K) d) : Late (Hits B z strict) (d/K) := by
  apply transport h
  rintro i j n ⟨v,mem,nz,F,p,rule,id,high,spread⟩
  refine ⟨v,mem,nz,F,p,rule,id,?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div, div_le_iff₀ hk,mul_comm _ K]
  exact high.trans (floor_of_moments B p F hk spread)

#print axioms avg_pos
#print axioms base_pos
#print axioms floor_of_moments
#print axioms sufficient
end Pool
