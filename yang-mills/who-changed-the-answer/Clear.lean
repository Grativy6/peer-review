import First
import BoxPrice
/-! Specialize the reserved coordinate to Wilson and carry the row through
the pairing. The row can depend on the volume and observation time. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
open SiteFloor
open AfterStep Separate
namespace Listening
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i

def Clear (F : C(Config i,ℂ)) (b : Bool) (p : Plan i (beta u i)) (r : Rows i) :=
  ∃ j, 0 < rowMass B r j ∧ signed B F b p r j = rowMass B r j

theorem clear_reading {F : C(Config i,ℂ)} {b : Bool} {p : Plan i (beta u i)} {r : Rows i}
    (ok : Ready B F b p r) (yes : Clear B F b p r) : 0 < RareResponse.reading B i p F := by
  obtain ⟨j,pos,id⟩ := yes
  have a : 0 < kept B F b p r 1 := by
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=fun k =>
      Separate.retained 1 (rowMass B r k) (signed B F b p r k))
      (fun k _ => ?_) (Finset.mem_univ j))
    · simpa [Separate.retained,id,abs_of_pos pos] using pos
    · unfold Separate.retained
      split
      · exact integral_nonneg fun x => mul_nonneg (wpos _ x ((B.d (cell i)).pos _)).le (sq_nonneg _)
      · exact le_rfl
  have t := good_rows B ok zero_lt_one.le
  rw [one_pow,one_mul] at t
  exact pos_of_mul_pos_right (a.trans_le t) (Real.exp_pos _).le

theorem clear_plan (ev : evenSite i) {n : ℕ} (hn : 0 < n) (bn : Budget (allowed u i) n)
    {v : series i} (ortho : inner ℂ (vac B i) v = 0)
    {F : C(Config i,ℂ)} (id : Represents B i v F) (nz : v ≠ 0) :
    ∃ b p r, Ready B F b p r ∧ Clear B F b p r ∧ AfterStep.scale u i n * ‖v‖^2 ≤ size B r := by
  obtain ⟨b,large⟩ := centered_spread B ortho id
  let T := fun j : Edge i => (AllAtOnce.turn j : SU 2 → Config i)
  have ct (j) : Continuous (T j) := by
    apply continuous_pi
    intro k
    by_cases e : k=j <;> simp [T,AllAtOnce.turn,e,continuous_const,continuous_id']
  have mult (j) (g h : SU 2) : T j (g*h) = T j g*T j h := by
    funext k
    by_cases e : k=j <;> simp [T,AllAtOnce.turn,e]
  have com (j k) (ne : j ≠ k) (g h : SU 2) : T j g*T k h=T k h*T j g :=
    AllAtOnce.commute ne g h
  have ac : IsCompact (allowed u i) :=
    (closed_size π₂ (MatrixFamily.rep_continuous (definingFamily 2)) _).isCompact
  have an : (allowed u i).Nonempty := Filter.nonempty_of_mem
    (show allowed u i ∈ 𝓝 (1 : SU 2) from sizes π₂
      (MatrixFamily.rep_continuous (definingFamily 2)) (radius_exact (B.coupling_pos _)).1)
  have rp : 0 < contrast u i := Real.exp_pos _
  have live : ∃ j, ¬ quiet T j (part F b) := by
    by_contra! bad
    rw [vanish B bad, mul_zero] at large
    exact (sq_pos_of_pos (norm_pos_iff.mpr nz)).not_ge large
  obtain ⟨j,active⟩ := live
  obtain ⟨y,a,hy,ha,pairs,le,pos,exactRow⟩ := reserve ν (suHaar 2) T ct mult (idle (i:=i)) com
    (wc (wave B i)) (fun x => wpos _ x ((B.d (cell i)).pos _)) rp
    (fun j g x => one_link B j g x) bn ac an (part F b) j active
  let p : Plan i (beta u i) := ⟨ev,fun j => (a j).1,fun j => (ha j).1,
    fun j k => quiet T k (a j).2,fun j k ne _ => (pairs j k ne).symm⟩
  refine ⟨b,p,fun j => (a j).2,?_,?_,?_⟩
  · intro j
    refine ⟨?_,(ha j).2⟩
    rintro _ ⟨k,ok,rfl⟩ x
    exact ok _ x
  · refine ⟨j,pos,?_⟩
    apply integral_congr_ae
    filter_upwards with x
    change weight (wave B i) x * (a j).2 x *
      (part F b x - part F b (T j (a j).1*x)) = weight (wave B i) x * ((a j).2 x)^2
    rw [← exactRow x,sq,mul_assoc]
  rw [vanish B hy,zero_add] at le
  rw [AfterStep.scale,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold size
  linarith only [large,le]

#print axioms clear_reading
#print axioms clear_plan
end Listening
