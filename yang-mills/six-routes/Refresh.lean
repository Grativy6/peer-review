import Scale
/-!
Read motion of the original, heated single-slice signal. Transfer
that estimate to the symmetric pair function. The update can act
on a larger stationary space than the two endpoints.
-/
open MeasureTheory Set Filter
open scoped InnerProductSpace
noncomputable section
namespace Refresh

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]

theorem track (f H : J) {N r ε : ℝ} (hn : ‖f‖^2 = N)
    (unit : inner ℝ f H = 1/2)
    (bound : 4*r*‖H‖^2 ≤ 1) (late : N ≤ (1+ε^2)*r) :
    4*N*‖H‖^2 ≤ 1+ε^2 ∧ ‖f - (2*N) • H‖^2 ≤ ε^2*N := by
  have n : 0 ≤ N := hn ▸ sq_nonneg _
  have b : 4*N*‖H‖^2 ≤ 1+ε^2 := by
    linarith only [mul_le_mul_of_nonneg_right late (sq_nonneg ‖H‖),
      mul_le_mul_of_nonneg_left bound (show 0 ≤ 1+ε^2 by positivity)]
  refine ⟨b,?_⟩
  rw [norm_sub_sq_real,hn,real_inner_smul_right,unit,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left b n]

theorem normalized [CompleteSpace J] (f : J) (r : ℝ) (hr : 0 < r)
    (A : ℝ → ℝ) (G : ℝ → J) (ig : Integrable G OneFunction.clock)
    (pair : ∀ t ∈ Ioo (0:ℝ) 1, inner ℝ f (G t) = 1/2)
    (posterior : ∀ t ∈ Ioo (0:ℝ) 1, (A t+r)^2*‖G t‖^2 ≤ A t) :
    let H := ∫ t, G t ∂OneFunction.clock
    inner ℝ f H = 1/2 ∧ 4*r*‖H‖^2 ≤ 1 := by
  intro H
  constructor
  · unfold H
    rw [← integral_inner ig]
    apply integral_eq_const
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))]
      with t ht
    exact pair t ht
  · have h (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 2*‖G t‖^2 ≤ 1/(2*r) := by
      have p := posterior t ht
      have nn := le_trans (by positivity : 0 ≤ (A t+r)^2*‖G t‖^2) p
      apply (le_div_iff₀ (by positivity : 0 < 2*r)).mpr
      apply le_of_mul_le_mul_right _ (show 0 < (A t+r)^2 by positivity)
      linarith only [mul_le_mul_of_nonneg_left p hr.le,sq_nonneg (A t-r)]
    have e := OneFunction.average_cost G ig (fun _ => 1/(2*r)) (integrable_const _) h
    rw [integral_const,probReal_univ,one_smul,
      le_div_iff₀ (by positivity : 0 < 2*r)] at e
    unfold H
    linarith only [e]

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

def factor (d τ ε : ℝ) := (1+ε^2)*τ / (d-2*ε)^2

theorem moved (f H : J) (B : J →ₗ[ℝ] L) {N d ε : ℝ}
    (hn : ‖f‖^2 = N) (hN : 0 < N) (he : 0 ≤ ε) (ok : 2*ε < d)
    (error : ‖f-(2*N) • H‖^2 ≤ ε^2*N)
    (lip : ∀ v, ‖B v‖ ≤ 2*‖v‖) (move : d*‖f‖ ≤ ‖B f‖) :
    (d-2*ε)^2 ≤ 4*N*‖B H‖^2 := by
  have small : ‖f-(2*N) • H‖ ≤ ε*‖f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [mul_pow,hn]
  have s := (lip _).trans (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 2))
  rw [map_sub,map_smul] at s
  have b := (norm_sub_norm_le (B f) ((2*N) • B H)).trans s
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*N)] at b
  have lower : (d-2*ε)*‖f‖ ≤ 2*N*‖B H‖ := by linarith only [move,b]
  have sq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr ok.le) (norm_nonneg _)) lower 2
  rw [mul_pow,hn] at sq
  apply le_of_mul_le_mul_right _ hN
  linarith only [sq]

theorem upper (f H : J) (B : J →ₗ[ℝ] L) {N r d τ ε a β E : ℝ}
    (hn : ‖f‖^2 = N) (hN : 0 < N) (he : 0 ≤ ε) (ok : 2*ε < d)
    (ha : 0 < a) (hb : 0 < β)
    (late : N ≤ (1+ε^2)*r)
    (unit : inner ℝ f H = 1/2) (bound : 4*r*‖H‖^2 ≤ 1)
    (lip : ∀ v, ‖B v‖ ≤ 2*‖v‖) (move : d*‖f‖ ≤ ‖B f‖)
    (travel : a*β*‖B H‖^2 ≤ τ*E) :
    ‖H‖^2 ≤ factor d τ ε / (a*β) * E := by
  obtain ⟨b,err⟩ := track f H hn unit bound late
  have k := moved f H B hn hN he ok err lip move
  have w : a*β*(d-2*ε)^2 ≤ 4*N*τ*E := by
    linarith only [mul_le_mul_of_nonneg_left k (mul_pos ha hb).le,
      mul_le_mul_of_nonneg_left travel hN.le]
  have pos := sub_pos.mpr ok
  have en : 0 < τ*E :=
    pos_of_mul_pos_right (show 0 < 4*N*(τ*E) by
        rw [← mul_assoc];exact lt_of_lt_of_le (by positivity) w)
        (by positivity : 0 ≤ 4*N)
  unfold factor
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < a*β),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (d-2*ε)^2)]
  linarith only [mul_le_mul_of_nonneg_right b en.le,
    mul_le_mul_of_nonneg_left w (sq_nonneg ‖H‖)]

#print axioms track
#print axioms normalized
#print axioms moved
#print axioms upper
end Refresh

