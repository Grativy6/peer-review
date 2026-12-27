import Minimal.Limit

/- Review 14 · Chris Pang with Hearthline.
   A client of Claude (Anthropic), formal-math/isp-hilbert-spaces at 6bb031d.
   We use the published tower, its finite fibers and splitting, and IsLimit.
   We do not invoke the published limit_step or invariant-subspace conclusion. -/

open Polynomial Filter Topology IspMinimal
open scoped InnerProductSpace
noncomputable section
namespace OneTail
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {𝔗 : Tower} {J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- Transfer a finite test to an honest contraction in the same polynomial ideal.
The polynomial and its degree may depend on the level. -/
theorem transfer (hT : 𝔗.IsLimit J T) (N : ℕ) (A : 𝔗.K N →L[ℂ] 𝔗.K N)
    (hA : A ∈ I1 (𝔗.T N)) :
    ∃ B ∈ I1 T, ∀ v : 𝔗.K N,
      ‖B (J N v) - J N (A v)‖ ≤ 𝔗.gam (N+1) / 3 * ‖v‖ := by
  obtain ⟨p, hp, hL⟩ := (Lconst_spec _).2 A hA
  let q := X ^ 2 * p
  let Q := aeval T q
  let e := 2 * (ell q * 𝔗.τ (N+1))
  have he : 0 ≤ e := mul_nonneg (by norm_num) (mul_nonneg (ell_nonneg q) (𝔗.τ_pos _).le)
  have small : 2 * e ≤ 𝔗.gam (N+1) / 3 := by
    have hl : ell q ≤ 2 * Lconst (𝔗.T N) := (ell_X2_mul_le p).trans (by linarith)
    have ht := mul_le_mul_of_nonneg_right hl (𝔗.τ_pos (N+1)).le
    rw [Tower.gam_succ]
    dsimp only [e]
    linarith
  have hQ : ‖Q‖ ≤ 1 + e := by
    have h := hT.aeval_norm N q
    change A = aeval (𝔗.T N) q at hp
    rw [← hp] at h
    exact h.trans (by exact add_le_add hA.2 le_rfl)
  let B := (((1+e)⁻¹ : ℝ) : ℂ) • Q
  have normB : ‖B‖ ≤ 1 := by
    dsimp only [B]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < 1+e)).2 (by simpa using hQ)
  have mem : B ∈ I1 T := by
    refine ⟨⟨C (((1+e)⁻¹ : ℝ) : ℂ) * p, ?_⟩, normB⟩
    rw [mul_left_comm, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine ⟨B, mem, fun v => ?_⟩
  have hlocal : ‖Q (J N v) - J N (A v)‖ ≤ e * ‖v‖ := by
    rw [hp]
    exact hT.aeval_inter N q v
  have back : Q - B = (e : ℂ) • B := by
    have undo : ((1+e : ℝ) : ℂ) • B = Q := by
      dsimp only [B]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_smul]
    rw [← undo, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul, add_sub_cancel_left]
  have diff : ‖Q - B‖ ≤ e := by
    rw [back, norm_smul, Complex.norm_real, Real.norm_of_nonneg he]
    simpa using mul_le_mul_of_nonneg_left normB he
  have ev := (Q - B).le_of_opNorm_le diff (J N v)
  rw [sub_apply, (J N).norm_map, norm_sub_rev] at ev
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Q (J N v)) _).trans
    ((add_le_add ev hlocal).trans (by nlinarith [mul_le_mul_of_nonneg_right small (norm_nonneg v)]))

/-- The target tail disappears because the finite comparison vector lies in range j. -/
theorem one_tail {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (j : E →ₗᵢ[ℂ] H) (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (A C : E →L[ℂ] E) (B : H →L[ℂ] H) (hb : ‖B‖ ≤ 1)
    {r s : ℝ} (hr : ‖A - C‖ ≤ r) (hs : 0 ≤ s)
    (close : ∀ v : E, ‖B (j v) - j (A v)‖ ≤ s * ‖v‖) :
    (⟪adj j y, C (adj j x)⟫_ℂ).re - (‖x - proj j x‖ + s + r) ≤ (⟪y, B x⟫_ℂ).re := by
  let v := adj j x
  have hv : ‖v‖ ≤ 1 := (norm_adj_le j x).trans hx.le
  have h1 : ‖B x - B (j v)‖ ≤ ‖x - proj j x‖ := by
    rw [← map_sub]
    simpa [proj, v] using B.le_of_opNorm_le hb (x - j v)
  have h2 := (close v).trans (mul_le_of_le_one_right hs hv)
  have h3 : ‖j (A v) - j (C v)‖ ≤ r := by
    rw [← map_sub, j.norm_map, ← sub_apply]
    exact ((A - C).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hr)
  have err : ‖B x - j (C v)‖ ≤ ‖x - proj j x‖ + s + r := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (j (A v)) _).trans (add_le_add ?_ h3)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (B (j v)) _).trans (add_le_add h1 h2)
  have eq : ⟪adj j y, C v⟫_ℂ = ⟪y, j (C v)⟫_ℂ := by
    rw [← inner_conj_symm, inner_adj, inner_conj_symm]
  have bound := (Complex.re_le_norm ⟪y, j (C v) - B x⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [hy, one_mul, norm_sub_rev, inner_sub_right, Complex.sub_re, ← eq] at bound
  exact sub_le_comm.mp (by simpa [v] using bound.trans err)

/-- The first usable Reach level is positive. Keep the extra half in its tail sum. -/
theorem budget (U : Tower) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    U.rho n k ≤ U.μ n * (1/8 - (1/2)^(k+3)) := by
  induction k with
  | zero => rw [U.rho_zero]; norm_num
  | succ k ih =>
    rw [U.rho_succ]
    have next := U.γ_le (n+k) n (by omega)
    rw [← U.gam_succ] at next
    have p : (1/2:ℝ)^(n+k+3) ≤ (1/2:ℝ)^(k+1+3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have a := next.trans (mul_le_mul_of_nonneg_right p (U.μ_pos n).le)
    rw [show (1/2:ℝ)^(k+3) = 2*(1/2:ℝ)^(k+1+3) by ring] at ih
    linarith

/-- Finite-level, positive witness. Both coarse projections are needed.
At the later level N only the input projection costs anything. -/
theorem witness (hJ : IsEmbed 𝔗.V J) (hT : 𝔗.IsLimit J T)
    (b k : ℕ) (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ex : ‖x - proj (J b) x‖ ≤ 1/8) (ey : ‖y - proj (J b) y‖ ≤ 1/8) :
    ∃ B ∈ I1 T, 3 * 𝔗.μ (b+1) / 8 - ‖x - proj (J (b+1+k)) x‖ ≤ (⟪y, B x⟫_ℂ).re := by
  let N := b+1+k
  have aux (z : H) (hz : ‖z‖ = 1) (ez : ‖z - proj (J b) z‖ ≤ 1/8) :
      ‖adj (J b) z‖ ≤ 1 ∧ 7/8 ≤ ‖adj (J b) z‖ ∧
      ‖adj (J N) z - 𝔗.up (b+1) k (𝔗.V b (adj (J b) z))‖ ≤ 1/8 := by
    refine ⟨(norm_adj_le _ z).trans hz.le, ?_, ?_⟩
    · have lb := norm_sub_norm_le z (proj (J b) z)
      rw [hz, norm_proj_eq] at lb
      linarith
    · have eq : adj (J N) (proj (J b) z) = 𝔗.up (b+1) k (𝔗.V b (adj (J b) z)) := by
        rw [proj, ← hJ.comp b]
        exact 𝔗.adj_J_up J hJ _ _ _
      rw [← eq, ← map_sub]
      exact (norm_adj_le _ _).trans ez
  obtain ⟨ux, lx, dx⟩ := aux x hx ex
  obtain ⟨uy, ly, dy⟩ := aux y hy ey
  obtain ⟨F, good, pos⟩ := 𝔗.fibers b k _ _ ux lx uy ly _ _ dx dy
  obtain ⟨A, hA, close⟩ := 𝔗.splitting (b+1) k F good
  obtain ⟨B, hB, localB⟩ := transfer hT N A hA
  have lower := one_tail (J N) x y hx hy A _ B hB.2 close
    (div_nonneg (𝔗.gam_nonneg (N+1)) (by norm_num : (0:ℝ) ≤ 3)) localB
  have total := budget 𝔗 (b+1) (by omega) (k+1)
  rw [𝔗.rho_succ] at total
  have nonneg := mul_nonneg (𝔗.μ_pos (b+1)).le
    (by positivity : 0 ≤ (1/2:ℝ)^(k+1+3))
  refine ⟨B, hB, ?_⟩
  have gp := 𝔗.gam_nonneg (N+1)
  dsimp only [N] at lower pos gp
  linarith

/-- One later level suffices for all admissible targets. The polynomial may vary.
Keep the finite bound as well, so the level explicitly witnesses the estimate. -/
theorem simultaneous (hJ : IsEmbed 𝔗.V J) (hT : 𝔗.IsLimit J T)
    (b : ℕ) (x : H) (hx : ‖x‖ = 1) (ex : ‖x - proj (J b) x‖ ≤ 1/8) :
    ∃ k : ℕ, ‖x - proj (J (b+1+k)) x‖ ≤ 𝔗.μ (b+1)/8 ∧
      ∀ y : H, ‖y‖ = 1 → ‖y - proj (J b) y‖ ≤ 1/8 →
        ∃ B ∈ I1 T, 𝔗.μ (b+1)/4 ≤ (⟪y, B x⟫_ℂ).re := by
  have small := (𝔗.proj_tendsto J hJ x).eventually
    (gt_mem_nhds (div_pos (𝔗.μ_pos (b+1)) (by norm_num : (0:ℝ) < 8)))
  obtain ⟨N, hN, hsmall⟩ := ((eventually_ge_atTop (b+1)).and small).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  refine ⟨k, hsmall.le, ?_⟩
  intro y hy ey
  obtain ⟨B,hB,h⟩ := witness hJ hT b k x y hx hy ex ey
  exact ⟨B,hB,le_trans (by linarith [hsmall.le]) h⟩

/-- A positive polynomial reading for every unit pair, without assuming a
putative invariant subspace or an annihilating target. -/
theorem positive (hJ : IsEmbed 𝔗.V J) (hT : 𝔗.IsLimit J T)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ B ∈ I1 T, 0 < (⟪y, B x⟫_ℂ).re := by
  have fine (z : H) := (𝔗.proj_tendsto J hJ z).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))
  obtain ⟨b, xb, yb⟩ := ((fine x).and (fine y)).exists
  obtain ⟨_, _, f⟩ := simultaneous hJ hT b x hx xb.le
  obtain ⟨B, hb, bound⟩ := f y hy yb.le
  exact ⟨B, hb, lt_of_lt_of_le (div_pos (𝔗.μ_pos _) (by norm_num)) bound⟩

#print axioms witness
#print axioms positive

end OneTail
