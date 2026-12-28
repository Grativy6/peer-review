import Forever

namespace Receipt
open Filter Cardinal
variable {I : Type}

/-- Coverage *by counting finite subsets* with no new pages. -/
noncomputable def share [Finite I] (p : Policy I) (k : ℕ) : ℝ :=
  (Nat.card (Set.range (office p k)) : ℝ) / (Nat.card (Page I k) : ℝ)

theorem pages_positive [Finite I] (k : ℕ) : 0 < Nat.card (Page I k) := by
  rw [total_pages]
  exact Nat.two_pow_pos _

theorem halves [Finite I] (p : Policy I) (k : ℕ) :
    share p k = (1/2 : ℝ)^k := by
  rw [share, filed, total_pages]
  push_cast
  rw [pow_add, one_div_pow]
  field_simp

theorem vanishes [Finite I] (p : Policy I) :
    Tendsto (share p) atTop (nhds 0) := by
  simp_rw [show share p = fun k => (1/2 : ℝ)^k from funext (halves p)]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Inside every finite page the repaired archive has infinitely many
witnesses. Change the policy once more on a fresh date, then keep it. -/
theorem inside [Finite I] (p : Policy I) (k : ℕ) (B : Page I k) :
    Cardinal.mk {h : History I // h.page k = B ∧ h ∈ archive p} = Cardinal.aleph0 := by
  classical
  obtain ⟨h,e,after⟩ := extend_page p k B
  have hf : (deviations p h).Finite := (Set.finite_Iio k).subset
    (fun i hi => lt_of_not_ge fun he => after i he hi)
  let f := fun n : ℕ => write p (initial h) (insert (k+n) (deviations p h))
  have flags (n : ℕ) : deviations p (f n) = insert (k+n) (deviations p h) := dates _ _ _
  have included (n : ℕ) : f n ∈ archive p := by
    change (deviations p (f n)).Finite
    rw [flags]
    exact hf.insert _
  have agrees (n : ℕ) : (f n).page k = B := by
    apply Eq.trans _ e
    apply (prefix_iff p _ _ k).mpr
    refine ⟨rfl,fun i hi => ?_⟩
    have ne : i ≠ k+n := by omega
    simp [flags,ne]
  let g : ℕ → {x : History I // x.page k = B ∧ x ∈ archive p} :=
    fun n => ⟨f n,agrees n,included n⟩
  have inj : Function.Injective g := by
    intro a b eq
    have ha : k+a ∈ deviations p (f a) := by rw [flags]; exact Set.mem_insert _ _
    have fe : f a = f b := congrArg Subtype.val eq
    rw [fe,flags,Set.mem_insert_iff] at ha
    exact Nat.add_left_cancel (ha.resolve_right (after _ (by omega)))
  have sub : {h : History I | h.page k = B ∧ h ∈ archive p} ⊆ archive p := fun _ hh => hh.2
  have bound := ((countable_archive p).mono sub).to_subtype
  have low := Cardinal.mk_le_of_injective inj
  rw [Cardinal.mk_nat] at low
  exact le_antisymm (Cardinal.mk_le_aleph0_iff.mpr bound) low

/-- No finite observation changes either cardinality. -/
theorem two_sizes [Finite I] (p : Policy I) (k : ℕ) (B : Page I k) :
    Cardinal.mk {h : History I // h.page k = B ∧ h ∈ archive p} = Cardinal.aleph0 ∧
    Cardinal.mk {h : History I // h.page k = B ∧ h ∉ archive p} = Cardinal.continuum :=
  ⟨inside p k B,beyond_any_list k B _ (countable_archive p)⟩

end Receipt
#print axioms Receipt.pages_positive
#print axioms Receipt.halves
#print axioms Receipt.vanishes
#print axioms Receipt.inside
#print axioms Receipt.two_sizes
