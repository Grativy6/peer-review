import EdgeVector
open Filter Real YM.PhysicalTime YM.OperatorForm YM.Mosco LastSignal
open scoped InnerProductSpace Topology
noncomputable section
namespace SecondVoice
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
  (nn : ∀ v : D.domain, 0 ≤ (inner ℂ v.val (D v)).re)
local notation "S" => heatFlow D sa nn


theorem generator {m : ℝ} {y : H} (line : Line D sa nn m y) :
    (y, (m:ℂ) • y) ∈ D.graph := by
  apply ((heat_laws D sa nn).2 _ _).mp
  have d : HasDerivAt (fun t : ℝ => 1-exp (-m*t)) m 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (-m)).exp.const_sub 1)
  have e : Tendsto (fun t : ℝ => t⁻¹*(1-exp (-m*t))) (𝓝[>] 0) (𝓝 m) := by
    simpa [smul_eq_mul] using d.tendsto_slope_zero_right
  apply (((Complex.continuous_ofReal.tendsto _).comp e).smul_const y).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with t ht
  simp only [Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sub,
    Complex.ofReal_one,mul_smul,sub_smul,one_smul,line.2.2 t (le_of_lt ht)]

theorem point {m : ℝ} {y : H} (line : Line D sa nn m y) :
    ∃ v : D.domain, v.val ∈ D.kerᗮ ∧ v.val ≠ 0 ∧ D v = (m:ℂ) • v.val := by
  obtain ⟨v,e,p⟩ := (LinearPMap.mem_graph_iff D).mp (generator D sa nn line)
  exact ⟨v,e.symm ▸ line.1,fun h => line.2.1 (e.symm.trans h),by rw [e];exact p⟩

theorem visibility {m : ℝ} (decay : CenteredDecay D sa (heatFlow D sa nn) m)
    {x : H} (hx : x ∈ D.kerᗮ) :
    ∃ y ∈ D.kerᗮ, (∀ t : ℝ, 0 ≤ t → scaled D sa nn m t y = y) ∧
      Tendsto (fun n => raw D sa nn x n / (q m)^n) atTop (𝓝 (q m * ‖y‖^2)) := by
  obtain ⟨y,hy,h,hfix⟩ := fixed D sa nn decay hx
  refine ⟨y,hy,hfix,?_⟩
  simp_rw [sampled]
  exact ((h.comp (tendsto_add_atTop_nat 1)).norm.pow 2).const_mul _

theorem if_silent {m : ℝ} (decay : CenteredDecay D sa (heatFlow D sa nn) m)
    (silent : ∀ y, ¬ Line D sa nn m y)
    (x : ℕ → H) (mem : ∀ j, x j ∈ D.kerᗮ) : Fades D sa nn x (q m) := by
  intro j
  obtain ⟨y,hy,hfix,lim⟩ := visibility D sa nn decay (mem j)
  have eq : y = 0 := by
    by_contra ne
    exact silent _ (unscale D sa nn hy ne hfix)
  simpa [eq] using lim

#print axioms generator
#print axioms point
#print axioms visibility
#print axioms if_silent
end SecondVoice
