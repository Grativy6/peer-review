import Fraction
/-! The constants are fixed before taking a larger spatial volume or a later reading. -/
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


structure Reading (i : ℕ × ℕ) (n : ℕ) (v : series i) where
  F : C(Config i,ℂ)
  b : Bool
  p : Plan i (beta u i)
  r : Rows i
  j : Edge i
  id : Represents B i v F
  large : ‖v‖^2 ≤ 2 * mass B F b
  ok : Complete B n F b p r j

variable {v : series i} {n : ℕ}
def Reading.partSize (z : Reading B i n v) := rowMass B z.r z.j
def Reading.relative (z : Reading B i n v) := z.partSize B / ‖v‖^2
def Reading.share (z : Reading B i n v) := Listening.toll B z.p z.r z.j / fullCost B z.p z.r

theorem normal (z : Reading B i n v) (hn : 0 < n) :
    z.relative B / (H u i * L u i) ≤ z.share B ∧
    z.share B ≤ (L u i * 2 * K u i n) * z.relative B := by
  let d := rowMass B z.r z.j
  let M := mass B z.F z.b
  have m : 0 < M := z.ok.nonflat
  have d0 : 0 < d := z.ok.top.2.1
  have bound : M ≤ ‖v‖^2 := cap_signal B z.id z.b
  have e := m.trans_le bound
  have big : ‖v‖^2 ≤ 2*M := z.large
  have sub : d/‖v‖^2 ≤ d/M := div_le_div_of_nonneg_left d0.le m bound
  have cmp : d/M ≤ 2 * (d/‖v‖^2) := by
    rw [← mul_div_assoc,div_le_div_iff₀ m e]
    linarith only [mul_le_mul_of_nonneg_left big d0.le]
  have hp : 0 < H u i := by unfold H contrast; positivity
  have lp : 0 < L u i := by unfold L contrast; positivity
  have kp : 0 < K u i n := by unfold K contrast; positivity
  obtain ⟨x,y⟩ := Guard.fraction B hn z.ok
  obtain ⟨a,b⟩ := priced B z.ok
  constructor
  · rw [div_mul_eq_div_div]
    exact (div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right sub hp.le).trans x) lp.le).trans a
  · apply b.trans
    apply (mul_le_mul_of_nonneg_left (y.trans (mul_le_mul_of_nonneg_left cmp kp.le)) lp.le).trans
    change L u i * (K u i n * (2 * (d / ‖v‖^2))) ≤ (L u i * 2 * K u i n) * (d / ‖v‖^2)
    exact le_of_eq (by ring)

theorem all_delays (l : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ V : ℕ, evenSite (l,V) →
      ∀ (z : ℕ → ∀ i, series i) (j k : ℕ), 0 < startArea B z (l,V) j k →
      ∃ w, OnPlane B z (l,V) j k w ∧ ∀ t : ℕ,
      let v := ((LongClock.trans B (l,V))^t) w
      ∃ a : Reading B (l,V) n v, 0 < a.partSize B ∧
        a.partSize B / contrast u (l,0) ≤ RareResponse.reading B (l,V) a.p a.F ∧
        a.relative B / (H u (l,0)*L u (l,0)) ≤ a.share B ∧
        a.share B ≤ (L u (l,0)*2*K u (l,0) n)*a.relative B := by
  obtain ⟨n,hn,budget⟩ := one_budget B l
  refine ⟨n,hn,?_⟩
  intro V ev z j k pos
  obtain ⟨w,mem,nz,orth,F,id⟩ := centered_endpoint B
    (x:=chosen B z (l,V) j) (y:=chosen B z (l,V) k) pos
  refine ⟨w,⟨mem,nz,orth⟩,?_⟩
  intro t v
  have hy : 0 < ‖v‖^2 := by simpa only [lengthSq,stride,pow_one] using live B nz 1 t
  have cen : inner ℂ (vac B (l,V)) v = 0 := (persistent B (l,V) t w).trans orth
  obtain ⟨ψ,rep⟩ := represents_later B id 1 t
  simp only [stride,pow_one] at rep
  obtain ⟨b,big⟩ := centered_spread B cen rep
  have mp : 0 < mass B ψ b := pos_of_mul_pos_right (hy.trans_le big) (by norm_num)
  obtain ⟨p,r,e,ok⟩ := achieves B ev hn (budget V) mp
  let a : Reading B (l,V) n v := ⟨ψ,b,p,r,e,rep,big,ok⟩
  exact ⟨a,ok.top.2.1,paid B ok.top,normal B a hn⟩

include B in
theorem volume_iff (l : ℕ) (hn : 0 < n) (V : ℕ → ℕ)
    (f : ∀ k : ℕ, ℕ → series (l,V k)) (a : ∀ k t, Reading B (l,V k) n (f k t)) :
    HasFloor (fun k t => (a k t).relative B) ↔ HasFloor (fun k t => (a k t).share B) :=
  floor_iff _ _ (L:=H u (l,0)*L u (l,0)) (R:=L u (l,0)*2*K u (l,0) n)
    (by unfold H L contrast; positivity) (by unfold L K contrast; positivity)
    (fun k t => normal B (a k t) hn)

#print axioms normal
#print axioms all_delays
#print axioms volume_iff
end Guard
