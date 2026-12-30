import Reports
noncomputable section
namespace EchoBox
def m (u v : ℝ) := (u-v)/(u+v)

theorem flip_left (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (u+v)/2 * (m u v - m (u/4) (4*v))^2 ≤ 16 * (2*u*v/(u+v)) := by
  have eq : (u+v)/2 * (m u v - m (u/4) (4*v))^2 =
      (225*u*v/(u+16*v)^2) * (2*u*v/(u+v)) := by
    unfold m
    field_simp
    ring
  rw [eq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity : (0:ℝ)<(u+16*v)^2)]
  nlinarith [mul_pos hu hv]

theorem flip_right (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (u+v)/2 * (m u v - m (4*u) (v/4))^2 ≤ 16 * (2*u*v/(u+v)) := by
  have swap (a b : ℝ) : m b a = -m a b := by unfold m; rw [add_comm b a,← neg_sub a b,neg_div]
  have h := flip_left v u hv hu
  rw [swap u v,swap (4*u) (v/4),neg_sub_neg,sub_sq_comm,add_comm v u,
    show 2*v*u = 2*u*v by ring] at h
  exact h

theorem posterior_step (p l U V : ℝ) (hp : U=l) (hm : V= -l) :
    p*U+(1-p)*V = l*(2*p-1) := by rw [hp,hm]; ring

theorem lazy_step (a p x l U V : ℝ) (hp : U=l) (hm : V= -l) (state : x = 2*p-1) :
    a*x+(1-a)*(p*U+(1-p)*V) = (a+(1-a)*l)*x := by
  rw [posterior_step p l U V hp hm,← state]
  ring

theorem ratio_after_delay (l J E : ℝ) (t : ℕ) (hl : 0 < l) (he : 0 < E) :
    (l^t)^2*J / ((l^t)^2*E) = J/E := by field_simp

#print axioms flip_left
#print axioms flip_right
#print axioms posterior_step
#print axioms lazy_step
#print axioms ratio_after_delay
end EchoBox
end
