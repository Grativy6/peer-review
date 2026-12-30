import Bank
import Optimum
/-! Combine the score price and orbit average. Each component chooses
its own test. The charge comes from a single vacuum slice. -/
open MeasureTheory BothTurns AllAtOnce OrchardDirection Pool YM.Wilson
open scoped ComplexOrder
noncomputable section
namespace RareResponse
set_option maxHeartbeats 1400000
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (K : C(X,C(X,ℂ))) (Ω : C(X,ℂ)) {r : ℝ}
    (kp : ∀ x y, 0 < K x y) (op : ∀ x, 0 < Ω x) (rp : 0 < r)
    (eig : ∀ x, (∫ y, (K x y).re*(Ω y).re ∂ν) = r*(Ω x).re)
    {I : Type*} [Fintype I] (h : I → X) (s : I → Set X)
    (cover : ∀ i j, i ≠ j → h i ∈ s j ∨ h j ∈ s i)
    (geometry : Separate (fun i => move (h i)) (fun _ _ => 0) (density K Ω r))
    {C : ℝ} (pc : 0 < C)
    (bal : ∀ i w, density K Ω r w ^2 ≤ C^2 * density K Ω r (move (h i)*w) *
      density K Ω r ((move (h i))⁻¹*w))

def rowValue (C : ℝ) (k : X) (S : Set X) (l : X → ℝ) :=
  ∫ x, (avg S (Pool.diff Ω k l) x)^2 / avg S (costWeight (weight Ω) k C) x ∂ν

def value (C : ℝ) (k : X) (S : Set X) (F : C(X,ℂ)) :=
  rowValue ν Ω C k S (fun x => (F x).re) + rowValue ν Ω C k S (fun x => (F x).im)

include kp op rp eig pc bal cover geometry in
theorem central {l m : X → ℝ} (cl : Continuous l) (cm : Continuous m) :
    (∑ j, rowValue ν Ω C (h j) (s j) l) ≤
      ∫ w : trip X, density K Ω r w * (l w.1 - m w.2.1)^2 ∂triple ν := by
  have cw := wc Ω
  have cp (x) := wpos Ω x (op x)
  have cq (j) : Continuous (costWeight (weight Ω) (h j) C) := by
    unfold costWeight; fun_prop
  have pq (j x) : 0 < costWeight (weight Ω) (h j) C x :=
    mul_pos (by positivity) (add_pos (cp _) (mul_pos pc (cp _)))
  have cd (j) : Continuous (Pool.diff Ω (h j) l) := by unfold Pool.diff; fun_prop
  choose f cf ok id using fun j => attain ν (s j) (cq j) (pq j) (cd j)
  have lift : Directed (fun i => move (h i)) (fun i w => f i w.1) := by
    intro i j ne
    rcases cover i j ne with a|a
    · exact Or.inl fun w => ok j (h i) a w.1
    · exact Or.inr fun w => ok i (h j) a w.1
  have le := pay (triple ν) (continuous_density K Ω) (positive_density K Ω kp op rp)
    (fun i => move (h i)) (fun i w => f i w.1) geometry lift
    (fun i => (cf i).comp continuous_fst) pc bal
    (g:=fun w => l w.1-m w.2.1) (by fun_prop)
  refine le_trans (le_of_eq ?_) le
  apply Finset.sum_congr rfl
  intro j _
  rw [reduced ν K Ω rp eig (h j) cl (cf j), bill_center ν K Ω rp eig (h j) C (cf j),
    cost_identity ν cw (h j) C (cf j), Pool.response]
  exact id j

include kp op rp eig pc bal cover geometry in
theorem center_pair (F G : C(X,ℂ)) :
    (∑ j, value ν Ω C (h j) (s j) F) ≤
      ∫ w : trip X, density K Ω r w * ‖F w.1-G w.2.1‖^2 ∂triple ν := by
  have re := central ν K Ω kp op rp eig h s cover geometry pc bal
    (Complex.continuous_re.comp F.continuous) (Complex.continuous_re.comp G.continuous)
  have im := central ν K Ω kp op rp eig h s cover geometry pc bal
    (Complex.continuous_im.comp F.continuous) (Complex.continuous_im.comp G.continuous)
  have cd := continuous_density K Ω (r:=r)
  have decomp (w : trip X) : density K Ω r w * ‖F w.1-G w.2.1‖^2 =
      density K Ω r w * ((F w.1).re - (G w.2.1).re)^2 +
      density K Ω r w * ((F w.1).im - (G w.2.1).im)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im];ring
  simp_rw [decomp,value]
  rw [Finset.sum_add_distrib, integral_add (int (triple ν) (f:=fun w =>
    density K Ω r w * ((F w.1).re - (G w.2.1).re)^2) (by fun_prop)) (int (triple ν) (by fun_prop))]
  exact add_le_add re im

#print axioms central
#print axioms center_pair
end RareResponse
