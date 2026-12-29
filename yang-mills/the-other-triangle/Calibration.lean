import OneFunction
/-!
Local identities. The jets in heat_balance are the product and
forward/backward heat rules before integration. The vanishing of the
boundary flux is a separate part of the written proof.
-/
open Real
noncomputable section
namespace Calibration

theorem plaquette {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    1 - inner ℝ x y = ‖x-y‖^2/2 := by
  rw [norm_sub_sq_real,hx,hy]
  ring

theorem gaussian_product {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    ‖z-x‖^2/t + ‖z-y‖^2/(1-t) =
      ‖x-y‖^2 + ‖z-((1-t) • x+t • y)‖^2/(t*(1-t)) := by
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have h : 0 < 1-t := by linarith
  field_simp
  ring

/-- h solves (a h)' = Δ(a h)/(2β), a' = Δa/(2β), b' = -Δb/(2β).
The term gh is the gradient energy. The mixed derivative is u. -/
theorem heat_balance (a b h atime btime htime lapA lapB lapH u gh β : ℝ)
    (left : 2*β*atime=lapA) (right : 2*β*btime = -lapB)
    (flow : 2*β*(atime*h+a*htime)=lapA*h+2*u+a*lapH) :
    2*β*(atime*b*h^2+a*btime*h^2+a*b*2*h*htime) =
     b*(lapA*h^2+4*h*u+2*a*h*lapH+2*a*gh)-a*h^2*lapB-2*a*b*gh := by
  linear_combination 2*b*h*flow - b*h^2*left + a*h^2*right

theorem bridge_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y g j : E) (A r : ℝ)
    (direct : inner ℝ x g = A) (reverse : inner ℝ y j = A)
    (meet : inner ℝ y g = r) (meet' : inner ℝ x j = r) :
    inner ℝ (x+y) ((2:ℝ)⁻¹ • (g+j)) = A+r := by
  rw [real_inner_smul_right,inner_add_left,inner_add_right,inner_add_right,
    direct,reverse,meet,meet']
  ring

/-- A squared norm bound per spatial face and per temporal pair. -/
theorem action_charge (β v s t : ℝ) (hb : 0 ≤ β)
    (spatial : s ≤ 4*v) (temporal : t ≤ 2*v) :
    (2-20*β)*v ≤ 2*v-β*(4*s+2*t) := by
  linarith only [mul_le_mul_of_nonneg_left spatial hb,mul_le_mul_of_nonneg_left temporal hb]

#print axioms plaquette
#print axioms gaussian_product
#print axioms heat_balance
#print axioms bridge_pair
#print axioms action_charge
end Calibration

