import Refresh
/-!
At a live matched word the heated vector loses a vanishing fraction
in its next fine step. Only two strictly positive physical returns
are used. There is no matching assumption at time zero.
-/
open Filter Set Real YM.PhysicalTime YM.Wilson
open scoped InnerProductSpace Topology
noncomputable section
namespace Refresh

theorem small_tolerance {m τ d : ℝ} (hd : 0 < d) (sharp : m*τ < d^2) :
    ∃ ε : ℝ, 0 < ε ∧ 2*ε < d ∧ m*factor d τ ε < 1 := by
  have c : ContinuousAt (fun e => m*factor d τ e) 0 := by
    unfold factor
    have g : ContinuousAt (fun e : ℝ => (d-2*e)^2) 0 := by fun_prop
    have b : (fun e : ℝ => (d-2*e)^2) 0 ≠ 0 := by simpa using hd.ne'
    have f : ContinuousAt (fun e : ℝ => (1+e^2)*τ) 0 := by fun_prop
    exact continuousAt_const.mul (f.div g b)
  have h : m*factor d τ 0 < 1 := by
    simp only [factor,zero_pow (by decide : 2 ≠ 0),add_zero,one_mul,mul_zero,sub_zero]
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < d^2)]
    linarith
  have i : ∀ᶠ e in 𝓝[>] (0:ℝ), m*factor d τ e < 1 :=
    (c.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)
  have j : ∀ᶠ e in 𝓝[>] (0:ℝ), e < d/2 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hd))
  obtain ⟨e,he,t,p⟩ := (i.and ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    j)).exists
  exact ⟨e,t,by linarith,he⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def hot (T : H →L[ℂ] H) (a : ℝ) (v : H) := (T^⌈1/a⌉₊) v
def ret (T : H →L[ℂ] H) (a : ℝ) (v : H) :=
  (inner ℂ (hot T a v) (T (hot T a v))).re

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    [∀ i, CompleteSpace (V i)] (T : ∀ i, V i →L[ℂ] V i) (a : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (az : Tendsto a atTop (𝓝 0))
    (phys : ∀ i, ∃ ω : V i, ∃ D : V i →ₗ.[ℂ] V i, VacuumHamiltonian (T i) (a i) ω D)
    (v : ∀ i, V i)
include ha az phys
theorem steady {u w : ℝ} (hw : 0 < w)
    (one : Tendsto (Later.read T a v 1) atTop (𝓝 u))
    (two : Tendsto (Later.read T a v 2) atTop (𝓝 w)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, 0 < ret (T i) (a i) (v i) ∧
      ‖hot (T i) (a i) (v i)‖^2 ≤ (1+ε^2)*ret (T i) (a i) (v i) := by
  have decay : Tendsto (fun x : ℝ => u * exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul u
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (decay.eventually (gt_mem_nhds hw))).exists
  have p : Tendsto (fun i => exp (-m*(1-a i))) atTop (𝓝 (exp (-m))) := by
    simpa using ((az.const_sub 1).const_mul (-m)).rexp
  have t : Tendsto (fun i => (1+ε^2)*exp (-m*a i)) atTop (𝓝 (1+ε^2)) := by
    simpa using (az.const_mul (-m)).rexp.const_mul (1+ε^2)
  filter_upwards [(one.mul p).eventually_lt two h,
    t.eventually (lt_mem_nhds (show (1:ℝ) < 1+ε^2 by nlinarith))] with i cmp cheap
  let x := hot (T i) (a i) (v i)
  have f : exp (-m*a i)*‖x‖^2 < ret (T i) (a i) (v i) := by
    by_contra! cap
    exact (not_le_of_gt cmp) (PairedRate.late_cap _ _ (ha i) hm (phys i) cap)
  refine ⟨lt_of_le_of_lt (by positivity) f,?_⟩
  have r := mul_le_mul_of_nonneg_right cheap.le (sq_nonneg ‖x‖)
  have k := mul_le_mul_of_nonneg_left f.le (show 0 ≤ 1+ε^2 by positivity)
  change ‖x‖^2 ≤ _
  linarith only [r,k]

#print axioms small_tolerance
#print axioms steady
end Refresh

