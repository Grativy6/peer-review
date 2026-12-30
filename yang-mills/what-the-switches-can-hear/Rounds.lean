import Slice
/-! All quantifiers stay in their original order. No rate is assumed by
the equivalences. The final bound isolates the remaining analytic question. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
namespace Pool
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

variable (z : ℕ → ∀ i, series i)

def Hits (strict : Bool) (i : ℕ × ℕ) (j n : ℕ) (d : ℝ) :=
  ∃ v ∈ Submodule.span ℂ ({wait B i 1 (chosen B z i j),wait B i 1 (chosen B z i n)}: Set (series i)),
    v ≠ 0 ∧ ∃ (ψ : C(Config i,ℂ)) (p : Plan i (beta u i)),
      (strict = true → p.full) ∧ Represents B i v ψ ∧
        d*mesh A i*‖v‖^2 ≤ strength B i p ψ

def Oriented (i : ℕ × ℕ) (j n : ℕ) (d : ℝ) :=
  ∃ v ∈ Submodule.span ℂ ({wait B i 1 (chosen B z i j),wait B i 1 (chosen B z i n)}: Set (series i)),
    v ≠ 0 ∧ ∃ (ψ : C(Config i,ℂ)) (p : DirectedGrid i (beta u i)),
      Represents B i v ψ ∧ d*mesh A i*‖v‖^2 ≤ pooled B i p ψ

def Late (Q : ℕ × ℕ → ℕ → ℕ → ℝ → Prop) (d : ℝ) :=
  ∃ᶠ j in atTop, ∃ᶠ n in atTop, j<n ∧ ∃ᶠ i in resolution, Q i j n d

theorem transport {Q R : ℕ × ℕ → ℕ → ℕ → ℝ → Prop} {d e : ℝ}
    (h : Late Q d) (move : ∀ i j n, Q i j n d → R i j n e) : Late R e :=
  h.mono fun j hj => hj.mono fun n hn => ⟨hn.1,hn.2.mono fun i => move i j n⟩

variable {i : ℕ × ℕ} {j n : ℕ} {d : ℝ}

theorem test_upper (h : EndTest B z i j n d) : Hits B z true i j n d := by
  obtain ⟨v,mem,nz,F,p,id,k⟩ := h
  exact ⟨v,mem,nz,F,fromGrid p,fun _ _ _ ne same => ⟨ne,same⟩,id,k.trans (full_upper B p F)⟩

theorem test_lower (h : Hits B z true i j n d) : EndTest B z i j n (d/8) := by
  obtain ⟨v,mem,nz,F,p,all,id,k⟩ := h
  obtain ⟨f,hf,c⟩ := select_masks B p F (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  refine ⟨v,mem,nz,F,p.putFull (all rfl) f hf,id,?_⟩
  change _ ≤ pooled B i (p.put f hf) F
  linarith only [k,c]

theorem directed_test_upper (h : Oriented B z i j n d) : Hits B z false i j n d := by
  obtain ⟨v,mem,nz,F,p,id,k⟩ := h
  exact ⟨v,mem,nz,F,fromDirected p,by simp,id,k.trans (directed_upper B p F)⟩

theorem directed_test_lower (h : Hits B z false i j n d) : Oriented B z i j n (d/8) := by
  obtain ⟨v,mem,nz,F,p,_,id,k⟩ := h
  obtain ⟨f,hf,c⟩ := select_masks B p F (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  exact ⟨v,mem,nz,F,p.put f hf,id,by linarith only [k,c]⟩

theorem original_iff :
    (∃ d > (0:ℝ), OftenEnd B z d) ↔ (∃ d > (0:ℝ), Late (Hits B z true) d) := by
  constructor
  · rintro ⟨d,hd,h⟩
    exact ⟨d,hd,transport (Q:=EndTest B z) h (fun _ _ _ => test_upper B z)⟩
  · rintro ⟨d,hd,h⟩
    exact ⟨d/8,by positivity,transport (R:=EndTest B z) h (fun _ _ _ => test_lower B z)⟩

theorem directed_iff :
    (∃ d > (0:ℝ), Late (Oriented B z) d) ↔ (∃ d > (0:ℝ), Late (Hits B z false) d) := by
  constructor
  · rintro ⟨d,hd,h⟩
    exact ⟨d,hd,transport h (fun _ _ _ => directed_test_upper B z)⟩
  · rintro ⟨d,hd,h⟩
    exact ⟨d/8,by positivity,transport h (fun _ _ _ => directed_test_lower B z)⟩

/-- Send the approximation parameter to one. No optimizing mask is required. -/
theorem limit_area (x y v : series i)
    (mem : v ∈ Submodule.span ℂ ({wait B i 1 x,wait B i 1 y}: Set (series i)))
    (nz : v ≠ 0) (p : Plan i (beta u i)) {F : C(Config i,ℂ)} (id : Represents B i v F) :
    area2 (wait B i 1 x) (wait B i 1 y) ≤
      Real.exp (-(k (mesh A i):ℝ)*(strength B i p F/(8*AllAtOnce.price*‖v‖^2)))*area2 x y := by
  let g := fun r : ℝ => Real.exp (-(k (mesh A i):ℝ)*
    (r^2 * strength B i p F/(8*AllAtOnce.price*‖v‖^2)))*area2 x y
  have cg : Continuous g := by unfold g; fun_prop
  have tend : Tendsto g (𝓝[<] 1) (𝓝 (g 1)) := cg.continuousWithinAt
  have b : area2 (wait B i 1 x) (wait B i 1 y) ≤ g 1 := by
    apply ge_of_tendsto tend
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr pos
    exact area_from_plan B x y v mem nz p id (le_of_lt pos) hr
  simpa only [g,one_pow,one_mul] using b

theorem without_masks {strict : Bool} (hd : 0 < d) (test : Hits B z strict i j n d) :
    area2 (wait B i 1 (chosen B z i j)) (wait B i 1 (chosen B z i n)) ≤
      q (rateOf (d/2))^2 * startArea B z i j n := by
  obtain ⟨v,mem,nz,F,p,_,id,ok⟩ := test
  have k₀ : 1 ≤ (k (mesh A i):ℝ)*mesh A i :=
    (div_le_iff₀ (B.spacing_pos (cell i))).mp (Nat.le_ceil _)
  apply (limit_area B _ _ v mem nz p id).trans
  apply mul_le_mul_of_nonneg_right _ (area_nn _ _)
  simp only [q,← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  unfold rateOf
  have hp := price_pos
  have hv := norm_pos_iff.mpr nz
  have h := mul_le_mul_of_nonneg_left ok (Nat.cast_nonneg (α:=ℝ) (k (mesh A i)))
  have b := mul_le_mul_of_nonneg_right k₀ (show 0 ≤ d*‖v‖^2 by positivity)
  field_simp
  linarith only [h,b]

#print axioms transport
#print axioms test_upper
#print axioms test_lower
#print axioms directed_test_upper
#print axioms directed_test_lower
#print axioms original_iff
#print axioms directed_iff
#print axioms limit_area
#print axioms without_masks
end Pool
