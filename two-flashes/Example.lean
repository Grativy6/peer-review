import Directions

/-! Two legal decays at total initial energy 20. The sign of one
transverse component distinguishes them. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Flashes.Example
abbrev Space := EuclideanSpace ℝ (Fin 3)

def p : Space := !₂[4, 3, 0]
def q : Space := !₂[-4, -3, 0]
def r : Space := !₂[-4, 3, 0]

@[local simp] lemma component_three (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl

lemma dot (x y : Space) :
    ⟪x,y⟫ = y 0 * x 0 + y 1 * x 1 + y 2 * x 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]

def still : Event Space 5 10 where
  p := p
  q := q
  m := 10
  ep := by norm_num
  epos := by norm_num
  mp := by norm_num
  first := by rw [dot]; norm_num [p]
  second := by rw [dot]; norm_num [q]
  shell := by rw [dot]; norm_num [p,q]

def kicked : Event Space 5 10 where
  p := p
  q := r
  m := 8
  ep := by norm_num
  epos := by norm_num
  mp := by norm_num
  first := by rw [dot]; norm_num [p]
  second := by rw [dot]; norm_num [r]
  shell := by rw [dot]; norm_num [p,r]

def plane := {b : Space | ‖b‖ < 1 ∧ b 1 = 0}

theorem agree_in_plane (b : Space) (hb : b ∈ plane) :
    read b still = read b kicked ∧ body b still = body b kicked := by
  have eq : read b still = read b kicked := by
    simp [read, energy, still, kicked, dot, q, r, hb.2]
  have h := energy_sum b still
  rw [eq] at h
  exact ⟨eq,by linarith [energy_sum b kicked]⟩

theorem losses :
    loss still = 10 ∧ loss kicked = 12 ∧
    still.p+still.q = 0 ∧ kicked.p+kicked.q ≠ 0 := by
  simp only [ne_eq, ← no_recoil_iff]
  norm_num [loss,still,kicked]

def history (X : Event Space 5 10) (b : plane) := (read b.val X,body b.val X)

theorem no_plane_reader :
    ¬ ∃ d : (plane → (ℝ × ℝ) × ℝ) → ℝ, ∀ X, d (history X) = loss X := by
  rintro ⟨d,h⟩
  have e : history still = history kicked := by
    funext b
    exact Prod.ext (agree_in_plane b b.property).1 (agree_in_plane b b.property).2
  have eq := h still
  rw [e,h,losses.1,losses.2.1] at eq
  norm_num at eq

def axis (j : Fin 3) : Space := EuclideanSpace.single j (3/5 : ℝ)

theorem axis_speed (j : Fin 3) : ‖axis j‖ = 3/5 := by
  norm_num [axis,PiLp.norm_single,Real.norm_eq_abs]

theorem axis_gain (j : Fin 3) : gamma (axis j) = 5/4 := by
  have sq : Real.sqrt (1 - ((3:ℝ)/5)^2) = 4/5 := by
    rw [show 1 - ((3:ℝ)/5)^2 = (4/5:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [gamma,axis_speed,sq]; norm_num

theorem oblique :
    read (axis 1) still = (4,17/2) ∧ read (axis 1) kicked = (4,4) ∧
    body (axis 1) still = 25/2 ∧ body (axis 1) kicked = 17 := by
  simp only [read,body,energy,axis_gain]
  norm_num [still,kicked,p,q,r,axis,EuclideanSpace.inner_single_left]

theorem three_suffice : Identifies (Set.range axis) 5 10 := by
  have recover (u v : Space) (h : ∀ j, energy (axis j) 5 u = energy (axis j) 5 v) :
      u = v := by
    ext j
    have hh := h j
    rw [energy,energy,axis_gain] at hh
    simp only [axis,EuclideanSpace.inner_single_left] at hh
    norm_num at hh
    linarith
  intro X Y h
  have pE := recover X.p Y.p (fun i => congrArg Prod.fst (h (axis i) ⟨i,rfl⟩))
  have qE := recover X.q Y.q (fun i => congrArg Prod.snd (h (axis i) ⟨i,rfl⟩))
  rw [angle_determines,pE,qE]

theorem fewer_fail {n : ℕ} (hn : n < 3) (v : Fin n → Space) (hv : ∀ i, ‖v i‖ < 1) :
    ¬Identifies (Set.range v) 5 10 := by
  intro knows
  have bound := observer_bound v (by simp [Space]) hv (by norm_num) (by norm_num) knows
  simp [Space] at bound
  omega

theorem all_masses (m : ℝ) (lo : 0 < m) (hi : m ≤ 10) :
    ∃ Y : Event Space 5 10, Y.m = m ∧
      ∀ b ∈ plane, (read b Y).1 + (read b Y).2 = gamma b * 10 := by
  have miss : Submodule.span ℝ plane ≠ ⊤ := by
    intro full
    have ne : still.m ≠ kicked.m := by norm_num [still,kicked]
    exact ne (span_suffices plane (fun _ h => h.1) full still kicked
      (fun b hb => (agree_in_plane b hb).1))
  exact any_mass plane (by simp [Space]) miss m lo hi

#print axioms agree_in_plane
#print axioms losses
#print axioms no_plane_reader
#print axioms oblique
#print axioms three_suffice
#print axioms fewer_fail
#print axioms all_masses
end Flashes.Example
