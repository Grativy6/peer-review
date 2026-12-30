import LastSlice

/- Room B with APCI, building on the All at Once packet on Dust.
   The pairwise test may choose either orientation independently. -/
open MeasureTheory BothTurns AllAtOnce
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace OrchardDirection
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 490000

section Abstract
variable {X I : Type*} [Group X] (h : I → X) (f : I → X → ℝ) {p : X → ℝ}

/-- No orientation consistency between distinct pairs is required. -/
def Directed : Prop :=
  ∀ i j, i ≠ j → (∀ x, f j (h i*x) = f j x) ∨ (∀ x, f i (h j*x) = f i x)

theorem score_fixed (pos : ∀ x, 0 < p x) {i j : I}
    (comm : h i*h j=h j*h i)
    (sq : ∀ x,p (h i*(h j*x))*p x = p (h i*x)*p (h j*x))
    (mask : ∀ x,f j (h i*x)=f j x) (x : X) :
    score p (f j) (h j) (h i*x)=score p (f j) (h j) x := by
  have rev : (h j)⁻¹*h i=h i*(h j)⁻¹ :=
    (Commute.inv_left (show Commute (h j) (h i) from comm.symm)).eq
  have rel := sq ((h j)⁻¹*x)
  rw [mul_inv_cancel_left] at rel
  have frac : p (h i*((h j)⁻¹*x))/p (h i*x)=p ((h j)⁻¹*x)/p x := by
    rw [div_eq_div_iff (pos _).ne' (pos _).ne', mul_comm (p ((h j)⁻¹*x))]
    exact rel.symm
  unfold score
  rw [← mul_assoc,rev,mul_assoc,frac,mask,mask]

variable [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (cp : Continuous p) (pos : ∀ x, 0 < p x)
    (comm : ∀ i j,i≠j → h i*h j=h j*h i)
    (mix : ∀ i j,i≠j → ∀ x,p (h i*(h j*x))*p x=p (h i*x)*p (h j*x))
    (arrow : Directed h f) (cf : ∀ i, Continuous (f i))

include cp pos comm mix arrow cf in
theorem off_diagonal {i j : I} (ne : i≠j) :
    dot μ p (score p (f i) (h i)) (score p (f j) (h j))=0 := by
  have one (a b : I) (ab : a≠b) (fix : ∀ x, f b (h a*x)=f b x) :
      dot μ p (score p (f a) (h a)) (score p (f b) (h b))=0 :=
    invisible μ cp pos (cf a) (smooth_score cp pos (cf b) (h b)) (h a)
      (score_fixed h f pos (comm _ _ ab) (mix _ _ ab) fix)
  rcases arrow i j ne with yes|rev
  · exact one i j ne yes
  · refine Eq.trans ?_ (one j i ne.symm rev)
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_right_comm _ _ _)

variable [Fintype I] (unit : (∫ x, p x ∂μ)=1)
    (bd : ∀ i x, |f i x| ≤ 1) {C : ℝ} (pc : 0<C)
    (bal : ∀ i x,p x^2 ≤ C^2*p (h i*x)*p ((h i)⁻¹*x))

include cp pos comm mix arrow cf unit bd pc bal in
theorem real_total {g : X → ℝ} (cg : Continuous g) :
    (∑ i, readout μ p (f i) (h i) g ^ 2) ≤ (1+C)^2 * ∫ x, p x * g x ^ 2 ∂μ := by
  let R := fun i => score p (f i) (h i)
  have cs (i) : Continuous (R i) := smooth_score cp pos (cf i) (h i)
  have orth (i j) (ne : i≠j) : dot μ p (R i) (R j)=0 :=
    off_diagonal h f μ cp pos comm mix arrow cf ne
  have point (i) : dot μ p (R i) (R i) ≤ (1+C)^2 := by
    have e := score_price μ cp pos (h i) pc (bal i) (cf i) (bd i)
    rwa [unit,mul_one] at e
  have pair (i) : readout μ p (f i) (h i) g = dot μ p (R i) g :=
    (integrate μ cp pos (cf i) cg (h i)).symm
  have e : dot μ p g g=∫ x,p x*g x^2 ∂μ := by simp only [dot,sq,mul_assoc]
  simp_rw [pair]
  rw [← e]
  exact simultaneous μ cp pos cs (by positivity) orth point cg

include cp pos comm mix arrow cf unit bd pc bal in
theorem complex_total {g : X → ℂ} (cg : Continuous g) :
    (∑ i,((readout μ p (f i) (h i) (fun x => (g x).re))^2 +
      (readout μ p (f i) (h i) (fun x => (g x).im))^2))
        ≤ (1+C)^2 * ∫ x,p x*‖g x‖^2 ∂μ := by
  have bound {u : X → ℝ} (cu : Continuous u) := real_total h f μ cp pos comm mix arrow cf unit bd pc bal cu
  have a := bound (Complex.continuous_re.comp cg)
  have b := bound (Complex.continuous_im.comp cg)
  have decomp (x) : p x*‖g x‖^2 = p x*(g x).re^2+p x*(g x).im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
  simp_rw [decomp]
  rw [integral_add (BothTurns.int μ (f:=fun x => p x*(g x).re^2) (by fun_prop))
    (BothTurns.int μ (f:=fun x => p x*(g x).im^2) (by fun_prop)),mul_add,Finset.sum_add_distrib]
  exact add_le_add a b
end Abstract

#print axioms score_fixed
#print axioms off_diagonal
#print axioms real_total
#print axioms complex_total

/- The slice and four-color applications follow APCI's SpatialBank,
   SpatialSum, ColumnTurn and WholeSlice, with Directed in place of
   the two-way mask condition. All physical definitions are imported. -/
open YM.Wilson YM.Wilson.TorusProbe YM.Blocking
section Slice
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (ν : Measure X) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (K : C(X,C(X,ℂ))) (Ω : C(X,ℂ)) {r : ℝ}
    (kp : ∀ x y, 0 < K x y) (op : ∀ x, 0 < Ω x) (rp : 0 < r)
    (eig : ∀ x, (∫ y, (K x y).re*(Ω y).re ∂ν) = r*(Ω x).re)
    {I : Type*} [Fintype I] (h : I → X) (φ : I → X → ℝ)
    (arrow : Directed h φ)
    (geometry : Separate (fun i => move (h i)) (fun _ _ => 0) (density K Ω r))
    (regular : ∀ i, Continuous (φ i)) (bd : ∀ i x, |φ i x| ≤ 1)
    (unit : ‖ContinuousMap.toLp 2 ν ℂ Ω‖=1) {C : ℝ} (pc : 0 < C)
    (bal : ∀ i w, density K Ω r w ^2 ≤ C^2 * density K Ω r (move (h i)*w) *
      density K Ω r ((move (h i))⁻¹*w))

include kp op rp eig arrow geometry regular bd unit pc bal in
theorem center (F G : C(X,ℂ)) :
    (∑ i, signal ν Ω (φ i) (h i) F) ≤
      (1+C)^2 * ∫ w : trip X, density K Ω r w * ‖F w.1-G w.2.1‖^2 ∂triple ν := by
  have lift : Directed (fun i => move (h i)) (fun i w => φ i w.1) := by
    intro i j ne
    rcases arrow i j ne with a|a
    · exact Or.inl fun w => a w.1
    · exact Or.inr fun w => a w.1
  have le := complex_total (p:=density K Ω r)
    (fun i => move (h i)) (fun i w => φ i w.1) (triple ν)
    (continuous_density K Ω) (positive_density K Ω kp op rp)
    geometry.commute geometry.mixed lift (fun i => (regular i).comp continuous_fst)
    (probability ν K Ω op rp eig unit) (fun i w => bd i w.1) pc bal
    (g:=fun w => F w.1-G w.2.1) (by fun_prop)
  refine le_trans (le_of_eq ?_) le
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [signal,Complex.sub_re,Complex.sub_im]
  rw [reduced ν K Ω rp eig (h i) (f:=fun x => (F x).re) (g:=fun x => (G x).re) (by fun_prop) (regular i),
      reduced ν K Ω rp eig (h i) (f:=fun x => (F x).im) (g:=fun x => (G x).im) (by fun_prop) (regular i)]
end Slice

open scoped Classical
theorem same_total {α : Type*} (U V : Fintype α) (f : α → ℝ) :
    (∑ j ∈ @Finset.univ α U,f j) = (∑ j ∈ @Finset.univ α V,f j) := by
  rw [Subsingleton.elim U V]

section Physical
variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (π : G →* (W ≃ₗᵢ[ℂ] W)) (hπ : ∀ v, Continuous (fun g => π g v))
    {N : ℕ} [NeZero N] {β : ℝ} (hb : 0 < β)
local notation "E" => TorusEdges N
local notation "ν" => productHaar E μ
local notation "J" => ContinuousMap.toLp 2 ν ℂ
local notation "H" => torusSector μ N
local notation "K" => slabKernel π hπ β (torusPotential π hπ N β false)
local notation "R" => kernelOperator ν K
variable (d : Slice μ π hπ β false N) (T : torusSector μ N →L[ℂ] torusSector μ N)
    (step : IsWilsonStep μ π hπ N β false T)

include hb step in
theorem sparse (hN : 2 ≤ N)
    {D : Set E} (sp : SparseColumns D) (g : D → G) (φ : D → (E → G) → ℝ)
    (regular : ∀ j,Continuous (φ j)) (bd : ∀ j x,|φ j x|≤1)
    (arrow : Directed (fun j : D => turn j.val (g j)) φ)
    (small : ∀ j, Size π (g j) (radius β))
    (v : H) (F : C(E → G,ℂ)) (id : v.val = J (d.Ω*F)) :
    (∑ j : D, signal ν d.Ω (φ j) (turn j.val (g j)) F) ≤
      AllAtOnce.price * (‖v‖^2 - ‖T v‖^2) := by
  have kp : ∀ x y, 0 < K x y := slab_kernel_pos _ _ _ _
  have rp : 0 < ‖R‖ := norm_pos_iff.mpr (kernel_operator_ne_zero ν K kp)
  have heig : R (J d.Ω) = (‖R‖:ℂ) • J d.Ω := (normalized_fixed_iff _ rp _).mp d.vac
  have eq := ground_row ν K d.Ω ‖R‖ kp heig
  obtain ⟨G₀,next⟩ := BothTurns.realize μ π hπ d T step v
  rw [← step_prediction μ π hπ d T step v F G₀ id next]
  have geometry := separate π hπ β d.Ω ‖R‖ sp g (fun _ _ => 0)
    ⟨fun _ => continuous_const,fun _ _ => by norm_num,fun _ _ _ _ => rfl⟩
  exact center ν K d.Ω kp d.pos rp eq (fun j : D => turn j.val (g j)) φ
    arrow geometry regular bd d.unit (Real.exp_pos 1)
    (fun j => two_wings π hπ β d.Ω ‖R‖ hb hN j.val (small j)) F G₀

include hb step in
theorem four_cost (hN : 2 ≤ N) (even : 2 ∣ N) (g : E → G) (φ : E → (E → G) → ℝ)
    (regular : ∀ j,Continuous (φ j)) (bd : ∀ j x,|φ j x|≤1)
    (arrow : ∀ i j,i≠j → color even i=color even j →
      (∀ x, φ j (turn i (g i)*x)=φ j x) ∨ (∀ x, φ i (turn j (g j)*x)=φ i x))
    (small : ∀ j, Size π (g j) (radius β))
    (v : H) (F : C(E → G,ℂ)) (id : v.val = J (d.Ω*F)) :
    (∑ j, signal ν d.Ω (φ j) (turn j (g j)) F) ≤
      4 * AllAtOnce.price * (‖v‖^2 - ‖T v‖^2) := by
  let f := fun j => signal ν d.Ω (φ j) (turn j (g j)) F
  let bound := AllAtOnce.price * (‖v‖^2 - ‖T v‖^2)
  have part (c : Color) :
      (∑ j : {i // color even i=c}, f j.val) ≤ bound := by
    apply le_trans _ (sparse μ π hπ hb d T step hN (four even c) (fun i => g i.val) (fun i => φ i.val)
      (fun i => regular i.val) (fun i => bd i.val)
      (fun i j ne => arrow _ _ (fun eq => ne (Subtype.ext eq)) (i.property.trans j.property.symm))
      (fun i => small i.val) v F id)
    apply le_of_eq
    exact same_total _ _ (fun j : {i // color even i=c} => f j.val)
  change (∑ i,f i) ≤ _
  rw [← Fintype.sum_fiberwise (color even) f]
  apply le_trans (Finset.sum_le_sum (fun c _ => part c))
  rw [Finset.sum_const,Finset.card_univ,AllAtOnce.count,nsmul_eq_mul,Nat.cast_ofNat]
  simp only [bound,mul_assoc]
  exact le_rfl
end Physical

#print axioms center
#print axioms same_total
#print axioms sparse
#print axioms four_cost

section Last
open ProbabilityTheory Filter YM.OperatorForm YM.PhysicalTime
  YM.Marginal YM.Flux YM.Variational135 Refresh TurnBack
open scoped ProbabilityTheory Topology
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open SecondVoice StandingRoom LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

structure DirectedGrid (i : ℕ × ℕ) (β : ℝ) where
  even : evenSite i
  rot : Edge i → SU 2
  small : ∀ j, Size π₂ (rot j) (radius β)
  mask : Edge i → (Config i → ℝ)
  cont : ∀ j, Continuous (mask j)
  bd : ∀ j x, |mask j x| ≤ 1
  arrow : ∀ j k, j ≠ k → color even j = color even k →
    (∀ x,mask k (turn j (rot j)*x)=mask k x) ∨ (∀ x,mask j (turn k (rot k)*x)=mask j x)

def DirectedGrid.ofGrid {i : ℕ × ℕ} {β : ℝ} (p : Grid i β) : DirectedGrid i β :=
  ⟨p.even,p.rot,p.size,p.mask,p.cont,p.bd,fun j k ne same => Or.inl (p.localMask j k ne same)⟩

def pooled (i : ℕ × ℕ) (p : DirectedGrid i (beta u i)) (F : C(Config i,ℂ)) :=
  ∑ j : Edge i, signal (BothTurns.law i) (wave B i) (p.mask j) (turn j (p.rot j)) F

theorem preserves (i : ℕ × ℕ) (p : Grid i (beta u i)) (F : C(Config i,ℂ)) :
    pooled B i (.ofGrid p) F = combined B i p F := rfl

theorem one_slice (i : ℕ × ℕ) (p : DirectedGrid i (beta u i)) {v : series i} {F : C(Config i,ℂ)}
    (id : Represents B i v F) :
    pooled B i p F ≤ 4*AllAtOnce.price * (‖v‖^2 - ‖LongClock.trans B i v‖^2) :=
  four_cost μ₂ π₂ hπ₂ (B.coupling_pos (cell i)) (B.d (cell i))
    _ (B.step (cell i)) (side_ge (cell i)) p.even p.rot p.mask p.cont p.bd p.arrow p.small _ _ id

theorem area (i : ℕ × ℕ) (x y v : series i)
    (mem : v ∈ Submodule.span ℂ ({wait B i 1 x,wait B i 1 y}: Set (series i)))
    (nz : v ≠ 0) (p : DirectedGrid i (beta u i)) {F : C(Config i,ℂ)} (id : Represents B i v F) :
    area2 (wait B i 1 x) (wait B i 1 y) ≤
      Real.exp (-(k (mesh A i):ℝ)*(pooled B i p F/(4*AllAtOnce.price*‖v‖^2)))*area2 x y := by
  rw [neg_mul,← mul_neg,Real.exp_nat_mul]
  apply area_back B i x y v mem nz
  let d := pooled B i p F/(4*AllAtOnce.price*‖v‖^2)
  have paid : 4*d*AllAtOnce.price*‖v‖^2 = pooled B i p F := by
    have h := price_pos
    have g := norm_pos_iff.mpr nz
    unfold d
    field_simp
  change ‖LongClock.trans B i v‖^2 ≤ (1-d)*‖v‖^2
  apply le_of_mul_le_mul_left _ price_pos
  linarith only [paid,one_slice B i p id]

#print axioms preserves
#print axioms one_slice
#print axioms area
end Last
end OrchardDirection
