import WholeSlice
/-! Use the responses of one signal at the far end of the block.
Positive-transfer log convexity propagates the cap backwards. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
namespace AllAtOnce
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
open Real (exp exp_pos log)
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)



section General
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →L[ℂ] V) (sym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))

include sym in
theorem trace_back (u : V) (n : ℕ) (d : ℝ)
    (last : ‖T ((T^n) u)‖^2 ≤ (1-d)*‖((T^n) u)‖^2) :
    ‖((T^n) u)‖^2 ≤ exp (-d)^n * ‖u‖^2 := by
  let f := fun j : ℕ => ‖((T^j) u)‖^2
  have convex (j : ℕ) : f (j+1)^2 ≤ f j*f (j+2) := by
    have e := TurnBack.convex (T^2) u T sym rfl j
    simp only [fun l => moments (T^2) u T sym rfl l] at e
    exact e
  have cap : f (n+1) ≤ exp (-d)*f n := by
    unfold f
    rw [pow_succ' T n,mul_apply_eq_comp]
    exact last.trans (mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp (-d)]) (sq_nonneg _))
  have s := PairedRate.half_chain f (fun _ => sq_nonneg _) convex (exp_pos _) cap
  have h := consecutive f _ (exp_pos _) s 0 n (Nat.zero_le _) (Nat.le_succ _)
  rw [Nat.sub_zero,mul_comm] at h
  simpa only [f,pow_zero,one_apply_eq_self] using h

end General

theorem area_back (i : ℕ × ℕ) (x y v : series i)
    (mem : v ∈ Submodule.span ℂ
      ({wait B i 1 x,wait B i 1 y}: Set (series i))) (nz : v ≠ 0)
    {d : ℝ} (last : ‖LongClock.trans B i v‖^2 ≤ (1-d)*‖v‖^2) :
    area2 (wait B i 1 x) (wait B i 1 y) ≤
      exp (-d)^(k (mesh A i))*area2 x y := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp mem
  let w := a • x+b • y
  have id : wait B i 1 w = a • wait B i 1 x+b • wait B i 1 y := by
    unfold w;rw [map_add,map_smul,map_smul]
  rw [← id] at nz last
  have nw : w ≠ 0 := fun eq => nz (by rw [eq,map_zero])
  have sym := (ProbeBridge.symm_norm _ _ _ (B.spacing_pos (cell i)) (B.physical (cell i))).1
  apply AllAtOnce.plane _ (firm B i 1).con _ _ w (Submodule.mem_span_pair.mpr ⟨a,b,rfl⟩) nw
  simp only [wait,one_mul] at last ⊢
  exact trace_back (LongClock.trans B i) sym w _ d last

theorem endpoint (i : ℕ × ℕ) (x y v : series i)
    (mem : v ∈ Submodule.span ℂ ({wait B i 1 x,wait B i 1 y}: Set (series i)))
    (nz : v ≠ 0) (p : Grid i (beta u i)) {F : C(Config i,ℂ)} (id : Represents B i v F)
    {d : ℝ} (pay : 4*d*AllAtOnce.price*‖v‖^2 ≤ combined B i p F) :
    area2 (wait B i 1 x) (wait B i 1 y) ≤
      exp (-d)^(k (mesh A i))*area2 x y := by
  apply area_back B i x y v mem nz
  apply le_of_mul_le_mul_left _ price_pos
  linarith only [pay,whole_slice B i p id]

/-- A numerical bound with the spatial response itself on the right. -/
theorem physical_area (i : ℕ × ℕ) (x y v : series i)
    (mem : v ∈ Submodule.span ℂ ({wait B i 1 x,wait B i 1 y}: Set (series i)))
    (nz : v ≠ 0) (p : Grid i (beta u i)) {F : C(Config i,ℂ)} (id : Represents B i v F) :
    area2 (wait B i 1 x) (wait B i 1 y) ≤
      exp (-(k (mesh A i):ℝ)*(combined B i p F/(4*AllAtOnce.price*‖v‖^2)))*area2 x y := by
  rw [neg_mul,← mul_neg,Real.exp_nat_mul]
  apply endpoint B i x y v mem nz p id
  have a := price_pos
  have b := norm_pos_iff.mpr nz
  apply le_of_eq
  field_simp

#print axioms trace_back
#print axioms area_back
#print axioms endpoint
#print axioms physical_area
end AllAtOnce
