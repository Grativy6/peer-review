import Endpoint
/-! A detector-free criterion: hide a single link and predict from all others.
The loss is the least squared residual among continuous invariant predictors. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
open SiteFloor
open AfterStep Separate
open Listening
namespace Guard
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i


def omitSet (j : Edge i) : Set (Config i) := Set.range (AllAtOnce.turn j : SU 2 → Config i)

def missing (F : C(Config i,ℂ)) (b : Bool) (j : Edge i) :=
  ∫ x, weight (wave B i) x *
    (part F b x - shrink (omitSet j) (weight (wave B i)) (part F b) x)^2 ∂ν

theorem missing_best (F : C(Config i,ℂ)) (b : Bool) (j : Edge i)
    (y : C(Config i,ℝ)) (blind : ∀ g : SU 2, ∀ x, y (AllAtOnce.turn j g*x) = y x) :
    missing B F b j ≤ ∫ x, weight (wave B i) x*(part F b x - y x)^2 ∂ν := by
  have pw x := wpos (wave B i) x ((B.d (cell i)).pos x)
  have fix : Pool.Fixed (omitSet j) y := by
    rintro _ ⟨h,rfl⟩; exact blind h
  rw [shrink_square ν (omitSet j) (wc (wave B i)) pw (part F b).continuous y.continuous fix]
  exact le_add_of_nonneg_right (integral_nonneg fun x => mul_nonneg (pw x).le (sq_nonneg _))

theorem delta_le (F : C(Config i,ℂ)) (b : Bool) (j : Edge i) (g : SU 2) :
    delta B F b j g ≤ H u i * missing B F b j := by
  let w := weight (wave B i)
  have cw := wc (wave B i)
  have pw x := wpos (wave B i) x ((B.d (cell i)).pos x)
  let y : C(Config i,ℝ) := ⟨shrink (omitSet j) w (part F b),
    shrink_cont (omitSet j) cw pw (part F b).continuous⟩
  let h := AllAtOnce.turn j g
  have inv : h⁻¹ = AllAtOnce.turn j g⁻¹ := by
    funext l;by_cases e : l=j <;> simp [h,AllAtOnce.turn,e]
  have cmp (x) : w (h⁻¹*x) ≤ contrast u i * w x := by rw [inv];exact one_link B _ _ _
  exact cap ν cw pw h cmp (part F b) y (shrink_fixed _ w (part F b) h ⟨g,rfl⟩)

theorem remove_bound {n : ℕ} (bn : Budget (allowed u i) n)
    (F : C(Config i,ℂ)) (b : Bool) (j : Edge i) :
    ∃ g ∈ allowed u i, missing B F b j ≤ K u i n * delta B F b j g := by
  let T : SU 2 → Config i := AllAtOnce.turn j
  have ct : Continuous T := by
    apply continuous_pi;intro l
    by_cases e : l=j <;> simp [T,AllAtOnce.turn,e,continuous_const,continuous_id']
  have mult (g h : SU 2) : T (g*h) = T g*T h := by
    funext k; by_cases e : k=j <;> simp [T,AllAtOnce.turn,e]
  have ac : IsCompact (allowed u i) :=
    (closed_size π₂ (MatrixFamily.rep_continuous (definingFamily 2)) _).isCompact
  have an : (allowed u i).Nonempty := Filter.nonempty_of_mem
    (show allowed u i ∈ 𝓝 (1 : SU 2) from sizes π₂
      (MatrixFamily.rep_continuous (definingFamily 2)) (radius_exact (B.coupling_pos _)).1)
  have pw x := wpos (wave B i) x ((B.d (cell i)).pos x)
  obtain ⟨g,ok,le⟩ := local_budget ν (suHaar 2) T ct mult (idle j)
    (wc (wave B i)) pw (show 0 < contrast u i from Real.exp_pos _) (one_link B j) bn ac an (part F b)
  let y : C(Config i,ℝ) := ⟨spin (suHaar 2) T (part F b),spin_cont _ _ ct (part F b).continuous⟩
  exact ⟨g,ok,(missing_best B F b j y (spin_fixed _ T mult (part F b))).trans le⟩

def worst (F : C(Config i,ℂ)) (b : Bool) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => missing B F b j)

theorem erase_bounds {v : series i} {n : ℕ} (bn : Budget (allowed u i) n) (a : Reading B i n v) :
    worst B a.F a.b ≤ K u i n * a.partSize B ∧
    a.partSize B ≤ H u i * worst B a.F a.b := by
  obtain ⟨⟨j,g,ok,eq⟩,top⟩ := a.ok.top.2.2.2
  constructor
  · apply Finset.sup'_le
    intro k _
    obtain ⟨z,hz,low⟩ := remove_bound B bn a.F a.b k
    exact low.trans (mul_le_mul_of_nonneg_left (top k z hz) (by unfold K contrast;positivity))
  · apply eq.ge.trans
    exact (delta_le B _ _ _ _).trans (mul_le_mul_of_nonneg_left (Finset.le_sup'
      (fun k => missing B a.F a.b k) (Finset.mem_univ j)) (by unfold H contrast;positivity))

#print axioms missing_best
#print axioms delta_le
#print axioms remove_bound
#print axioms erase_bounds
end Guard
