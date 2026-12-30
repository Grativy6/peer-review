import Part
/-! Construct a compatible collection of projected differences at every site.
Its weighted size bound has no dependence on the volume at fixed mesh. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
open SiteFloor
namespace AfterStep
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i

def contrast (u : ℕ → ℝ) (i : ℕ × ℕ) := Real.exp (24*beta u i)
def scale (u : ℕ → ℝ) (i : ℕ × ℕ) (n : ℕ) :=
  1 / (2 * contrast u i ^ 2 * (n:ℝ)^2)

abbrev Rows (i : ℕ × ℕ) := Edge i → C(Config i,ℝ)
def size (r : Rows i) := ∑ j, readingSize ν (weight (wave B i)) (r j)

def Ready (F : C(Config i,ℂ)) (b : Bool) (p : Plan i (beta u i)) (r : Rows i) :=
  ∀ j, Fixed (p.turns j) (r j) ∧
    source ν (fun l => AllAtOnce.turn l) (weight (wave B i)) (part F b) j (p.rot j,r j)

theorem prepared_rows (ev : evenSite i) {n : ℕ} (hn : 0 < n) (bn : Budget (allowed u i) n)
    {v : series i} (ortho : inner ℂ (vac B i) v = 0)
    {F : C(Config i,ℂ)} (id : Represents B i v F) :
    ∃ b p r, Ready B F b p r ∧ scale u i n * ‖v‖^2 ≤ size B r := by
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
  obtain ⟨y,a,hy,ha,pairs,le⟩ := build ν (suHaar 2) T ct mult (idle (i:=i)) com
    (wc (wave B i)) (fun x => wpos _ x ((B.d (cell i)).pos _)) rp
    (fun j g x => one_link B j g x) bn ac an (part F b)
  let p : Plan i (beta u i) := ⟨ev,fun j => (a j).1,fun j => (ha j).1,
    fun j k => quiet T k (a j).2,fun j k ne _ => (pairs j k ne).symm⟩
  refine ⟨b,p,fun j => (a j).2,?_,?_⟩
  · intro j
    refine ⟨?_,(ha j).2⟩
    rintro _ ⟨k,ok,rfl⟩ x
    exact ok _ x
  rw [vanish B hy,zero_add] at le
  rw [scale,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold size
  linarith only [large,le]

include B in
theorem one_budget (l : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ V : ℕ, Budget (allowed u (l,V)) n := by
  let : ConnectedSpace (SU 2) := YM.Spin130.connected
  obtain ⟨n,pos,bn⟩ := budget_exists (allowed u (l,0))
    (sizes π₂ (MatrixFamily.rep_continuous (definingFamily 2))
      (radius_exact (B.coupling_pos (cell (l,0)))).1)
  exact ⟨n,pos,fun _ => bn⟩

theorem volume (l : ℕ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ V : ℕ, evenSite (l,V) →
      ∀ (v : series (l,V)), inner ℂ (vac B (l,V)) v = 0 →
      ∀ F, Represents B (l,V) v F →
      ∃ b p r, Ready B F b p r ∧ b₀ * ‖v‖^2 ≤ size B r := by
  obtain ⟨n,hn,bn⟩ := one_budget B l
  have rp : 0 < contrast u (l,0) := Real.exp_pos _
  refine ⟨scale u (l,0) n,by unfold scale; positivity,?_⟩
  intro V ev v orth F id
  exact prepared_rows B ev hn (bn V) orth id

#print axioms prepared_rows
#print axioms one_budget
#print axioms volume
end AfterStep
