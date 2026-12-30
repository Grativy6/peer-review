import LatePair

/-! Extend After Any Step, Order.lean, to both sides of the budget. Each later witness ignores all
previously removed coordinates. This gives one safe direction per pair. -/
namespace Guard
variable {E V W : Type*} [DecidableEq E] [Nonempty W]
    (flat : E → V → Prop) (valid fixed : E → W → Prop)
    (cost : V → ℝ) (score : E → W → ℝ) (K H : ℝ)

theorem track (ok : Finset E → V → Prop)
    (step : ∀ (s : Finset E) (j : E), j ∉ s → ∀ f : V,
      (∀ k, k ∉ insert j s → flat k f) →
      ok (insert j s) f → ∃ (y : V) (w : W), ok s y ∧ (∀ k, k ∉ s → flat k y) ∧ valid j w ∧
        (∀ k, k ∉ insert j s → fixed k w) ∧ cost f ≤ cost y + K * score j w ∧
        score j w ≤ H * (cost f - cost y))
    (s : Finset E) (f : V) (hf : ∀ k, k ∉ s → flat k f) (init : ok s f) :
    ∃ (y : V) (w : E → W), (∀ k, flat k y) ∧
      (∀ j ∈ s, valid j (w j)) ∧
      (∀ j ∈ s, ∀ k, k ∉ s → fixed k (w j)) ∧
      (∀ j ∈ s, ∀ k ∈ s, j ≠ k → fixed j (w k) ∨ fixed k (w j)) ∧
      cost f ≤ cost y + K * ∑ j ∈ s, score j (w j) ∧
      (∑ j ∈ s, score j (w j)) ≤ H * (cost f - cost y) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨w⟩ := (inferInstance : Nonempty W)
    exact ⟨f, fun _ => w, fun k => hf k (by simp), by simp, by simp, by simp, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨u,v,validU,hu,hv,priorSafe,debit,limit⟩ := step s j hj f hf init
    obtain ⟨y,w,hy,hw,outside,pairs,rest,rem⟩ := ih u hu validU
    let wNew := fun k => if k = j then v else w k
    have head_eq : wNew j = v := ite_eq_left rfl
    have old_eq (k) (hk : k ∈ s) : wNew k = w k :=
      ite_eq_right (show k ≠ j from fun e => hj (e ▸ hk))
    refine ⟨y,wNew,hy,?_,?_,?_,?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with eq | h
      · subst k
        rw [head_eq]
        exact hv
      · rw [old_eq k h]
        exact hw k h
    · intro k hk l hl
      rcases Finset.mem_insert.mp hk with eq | h
      · subst k
        rw [head_eq]
        exact priorSafe l hl
      · rw [old_eq k h]
        exact outside k h l (fun hls => hl (Finset.mem_insert.mpr (Or.inr hls)))
    · intro k hk l hl ne
      rcases Finset.mem_insert.mp hk with eq | h
      · subst k
        have hls := (Finset.mem_insert.mp hl).resolve_left ne.symm
        rw [old_eq l hls]
        exact Or.inl (outside l hls j hj)
      · rw [old_eq k h]
        rcases Finset.mem_insert.mp hl with eq | hls
        · subst l
          exact Or.inr (outside k h j hj)
        · rw [old_eq l hls]
          exact pairs k h l hls ne
    · have same : (∑ k ∈ s, score k (wNew k)) = ∑ k ∈ s, score k (w k) :=
        Finset.sum_congr rfl fun k hk => congrArg (score k) (old_eq k hk)
      rw [Finset.sum_insert hj,head_eq,same]
      refine ⟨?_,by linarith only [limit,rem]⟩
      exact debit.trans ((add_le_add rest (le_refl (K * score j v))).trans_eq (by ring))

#print axioms track
end Guard
