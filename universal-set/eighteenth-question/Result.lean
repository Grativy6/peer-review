import Audit

namespace ArrowGrid

/-- All optima for the same n, with the promise stated separately. -/
theorem prices (n : ℕ) (hn : 2 ≤ n) :
    (∃ P : Plan n (Grid n) (n+1), Recovers P) ∧
    (∀ k (P : Plan n (Grid n) k), Recovers P → n+1 ≤ k) ∧
    (∃ S : Finset (Cell n), Separates S ∧ S.card = 2*n-1) ∧
    (∀ S : Finset (Cell n), Separates S → 2*n-1 ≤ S.card) ∧
    (∃ P : Plan n Bool (n*n), Checks P) ∧
    (∀ k (P : Plan n Bool k), Checks P → n*n ≤ k) := by
  let a : Fin n := ⟨0,by omega⟩
  have both := fixed_upper a
  refine ⟨?_,fun _ => adaptive_lower hn, ⟨cross a, both.1, ?_⟩,
    ?_, audit_upper n, fun _ => audit_lower hn⟩
  · rw [Nat.add_comm]
    exact ⟨_,adaptive_upper a⟩
  · omega
  · intro S h
    have := fixed_lower a S h
    omega

theorem seventeen :
    (∃ P : Plan 17 (Grid 17) 18, Recovers P) ∧
    (∀ k (P : Plan 17 (Grid 17) k), Recovers P → 18 ≤ k) ∧
    (∃ S : Finset (Cell 17), Separates S ∧ S.card = 33) ∧
    (∀ S : Finset (Cell 17), Separates S → 33 ≤ S.card) ∧
    (∃ P : Plan 17 Bool 289, Checks P) ∧
    (∀ k (P : Plan 17 Bool k), Checks P → 289 ≤ k) :=
  prices 17 (by decide)

-- Direct computation on 17 by 17 grids, without kernel reduction of the census.
def stripe : Grid 17 := rows (fun i => decide (i.val % 2 = 0))
def broken : Grid 17 := flip stripe (1,0)
def picture (M : Grid 17) :=
  (check M, ((interview 0).visited M).card, check ((interview 0).run M),
   decide ((interview 0).run M = M))
#eval picture (flat 17 true)
#eval picture stripe
#eval picture (cols (diag stripe))
#eval picture broken

end ArrowGrid

#print axioms ArrowGrid.pack_holds
#print axioms ArrowGrid.direct_classification
#print axioms ArrowGrid.check_spec
#print axioms ArrowGrid.census
#print axioms ArrowGrid.census17
#print axioms ArrowGrid.fixed_iff
#print axioms ArrowGrid.all_seen
#print axioms ArrowGrid.refutation
#print axioms ArrowGrid.two_extend
#print axioms ArrowGrid.any_flip
#print axioms ArrowGrid.prices
#print axioms ArrowGrid.seventeen
