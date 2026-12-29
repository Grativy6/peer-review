import SameStep
import LateFloor

/-!
Unconditional necessary costs on the torus. Even over all heating
times and both choices of spatial offset. A full certificate must
pay at least the displayed price. The lower price itself does not
require any choice of bridge data or any continuum matching.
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

variable [NeZero N]
variable {β : ℝ} {r : Bool}
local notation "μ₂" => suHaar 2
local notation "ν" => productHaar (TorusEdges N) μ₂
local notation "K" => slabKernel π₂ hπ₂ β (torusPotential π₂ hπ₂ N β r)
local notation "A" => kernelOperator ν K
local notation "Γ" => gaugeRep (Prod.fst : TorusEdges N → Torus3 N) (endPoint torusShift) μ₂

local notation "S" => torusSector μ₂ N
local notation "J" => ContinuousMap.toLp 2 ν ℂ

omit [NeZero N] in
theorem budget_pos (h : 0 < N) : 0 < budget N := by
  have := shellConstant_pos 8
  unfold budget
  positivity

def Prices {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (v : H) (a β L : ℝ) : Prop :=
  (∀ k : ℕ, let u := (T^k) v
    0 < LateFloor.read T u ∧ LateFloor.read T u < ‖u‖^2 ∧
    L ≤ LateFloor.floorCost T u a) ∧
  (∀ C : ℝ, 0 ≤ C →
     let u := (T^⌈1/a⌉₊) v
     LateFloor.read T u ≤ β*C/(1+β*C)*‖u‖^2 → L ≤ a*β*C)

omit [NeZero N] in
theorem applies {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {v : H} {a L : ℝ} (price : Prices T v a β L)
    {B F : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {b : PairScale.Probe B F} {C : ℝ} (proof : PairScale.Certified T a β v b C) :
    L ≤ a*β*C := by
  unfold PairScale.Certified at proof
  dsimp only at proof
  exact price.2 C proof.static (OneFunction.sharp proof)

def WitnessAt (β a : ℝ) (r : Bool) (i j : Fin 6) (L : ℝ) : Prop :=
  letI : CompleteSpace S := (fixed_closed Γ).completeSpace_coe
  ∃ (d : Slice μ₂ π₂ hπ₂ β r N) (e : d.Center)
    (T : S →L[ℂ] S) (ω v : S) (D : S →ₗ.[ℂ] S),
    IsWilsonStep μ₂ π₂ hπ₂ N β r T ∧ VacuumHamiltonian T a ω D ∧
    ‖ω‖ = 1 ∧ ω.val = J d.Ω ∧ (positiveEnergies D).Nonempty ∧
    i ≠ j ∧ (⇑e.val =ᵐ[groundLaw ν d.Ω] ⇑(signal i j)) ∧
    v = physicalSignal d e ∧ inner ℂ ω v = 0 ∧ 1/10 ≤ ‖v‖^2 ∧
    (∃ k : Fin 3, mirror k v = -v) ∧ Prices T v a β L

abbrev Witness (n : ℕ) [NeZero n] := WitnessAt (N:=n)

theorem exists_witness (hN : 2 ≤ N) (hb : 0 < β) {a : ℝ} (ha : 0 < a) (r : Bool) :
    ∃ i j, Witness N β a r i j (a*β / budget N - a) := by
  let : Nontrivial G := su_two_nontrivial
  let : CompleteSpace S := (fixed_closed Γ).completeSpace_coe
  obtain ⟨d,_⟩ := select_mode μ₂ π₂ hπ₂ r su_two_faithful hN hb ha
  obtain ⟨T,ω,D,step,unit,vac,phys,ne,_⟩ :=
    column_rows μ₂ π₂ hπ₂ _ r N su_two_faithful hN hb ha d
  obtain ⟨i,j,e,hij,he,mass,loss⟩ := trial d hb hN
  let v := physicalSignal d e
  have norm : ‖v‖ = ‖e‖ := same_norm d e
  have p : 1/10 ≤ ‖v‖^2 := norm.symm ▸ mass
  have c : inner ℂ ω v = 0 := same_center d e ω vac
  have b : β*(‖v‖^2-LateFloor.read T v) ≤ budget N*‖v‖^2 := by
    unfold LateFloor.read v
    rwa [same_norm,same_reading d e T step]
  have all := LateFloor.heated T v ha D phys c (lt_of_lt_of_le (by norm_num) p)
    hb (budget_pos (by omega : 0 < N)) b
  refine ⟨i,j,d,e,T,ω,v,D,step,phys,unit,vac,ne,hij,he,rfl,c,p,sign_flip d hb e hij he,all,?_⟩
  intro C hc u hit
  have e' := all ⌈1/a⌉₊
  rw [mul_assoc]
  exact e'.2.2.trans ((LateFloor.least T u ha e'.2.1 _ (mul_nonneg hb.le hc)).mp hit)

def priceLine (n : ℕ) : ℝ := (n:ℝ)/(480*shellConstant 8)-1/n

theorem growth : Tendsto priceLine atTop atTop := by
  have h := shellConstant_pos 8
  have limit : Tendsto (fun n : ℕ => (n:ℝ)/(480*shellConstant 8)) atTop atTop := by
    simp_rw [div_eq_mul_inv]
    exact Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro m
  filter_upwards [limit.eventually (eventually_ge_atTop (m+1)),eventually_ge_atTop 1]
    with n h₁ hn
  have q := (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (show (1:ℝ) ≤ n by exact_mod_cast hn))
  unfold priceLine
  rw [div_one] at q
  linarith

def Instance (r : Bool) (i j : Fin 6) (n : ℕ) : Prop :=
  ∃ h : NeZero (n^2), @Witness (n^2) h ((n:ℝ)^6) (1/n) r i j (priceLine n)

theorem untuned (r : Bool) {n : ℕ} (hn : 2 ≤ n) : ∃ i j, Instance r i j n := by
  have h : 0 < n := by omega
  have l : 2 ≤ n^2 := by nlinarith
  let nz : NeZero (n^2) := ⟨(by omega)⟩
  have hb : 0 < (n:ℝ)^6 := by positivity
  have ha : 0 < 1/(n:ℝ) := by positivity
  have eq : 1/(n:ℝ)*(n:ℝ)^6/budget (n^2)-1/(n:ℝ) = priceLine n := by
    have p := shellConstant_pos 8
    unfold budget priceLine
    push_cast
    field_simp
  obtain ⟨i,j,w⟩ := exists_witness l hb ha r
  rw [eq] at w
  exact ⟨i,j,nz,w⟩

theorem fixed_pair (r : Bool) : ∃ i j : Fin 6, ∀ M : ℝ,
    ∃ᶠ n in atTop, Instance r i j n ∧ M < priceLine n := by
  have h : ∃ᶠ n : ℕ in atTop, ∃ i j, Instance r i j n :=
    ((eventually_ge_atTop 2).mono (fun _ h => untuned r h)).frequently
  obtain ⟨i,hi⟩ := frequently_exists.mp h
  obtain ⟨j,hj⟩ := frequently_exists.mp hi
  exact ⟨i,j,fun M => hj.and_eventually (growth.eventually (eventually_gt_atTop M))⟩

#print axioms budget_pos
#print axioms applies
#print axioms exists_witness
#print axioms growth
#print axioms untuned
#print axioms fixed_pair
end SixRoutes

