import Direct
import Boffa.NewFoundations

/- Review 17. Cross-check two independently packaged definitions on the
   *same* binary relation. No assumption that it came from either construction. -/
open Boffa Boffa.MembershipLanguage Boffa.NewFoundations
open Direct.DB

namespace SameUniverse
universe u
variable {M : Type u} {R : M → M → Prop}

abbrev H := Boffa.MembershipLanguage.Formula
abbrev D := Direct.DB.Formula

/-- The semantic right side of Boffa.NewFoundations.models. -/
def Scheme (R : M → M → Prop) : Prop :=
  (∀ a b : M, (∀ x, R x a ↔ R x b) → a = b) ∧
  ∀ (n : ℕ) (p : H (n+1)), Stratified p → ∀ v : Fin n → M,
    ∃ y, ∀ x, R x y ↔ Realize R p (extend x v)

def erase : {n : ℕ} → H n → D
  | _, .falsum => .bot
  | _, .equal i j => .eq i.val j.val
  | _, .member i j => .mem i.val j.val
  | _, .implies p q => .imp (erase p) (erase q)
  | _, .all p => .imp (.ex (.imp (erase p) .bot)) .bot

def trim {α : Type u} (n : ℕ) (v : ℕ → α) (i : Fin n) : α := v i.val

theorem trim_push {α : Type u} (n : ℕ) (v : ℕ → α) (x : α) :
    trim (n+1) (push x v) = extend x (trim n v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [trim, push, extend]

theorem erase_strat {n : ℕ} (p : H n) (t : ℕ → ℕ) :
    (erase p).Strat t ↔ Stratifies id p (trim n t) := by
  induction p generalizing t with
  | falsum | equal => rfl
  | member => exact eq_comm
  | implies p q hp hq => exact and_congr (hp t) (hq t)
  | all p ih =>
    change ((∃ k, (erase p).Strat (push k t) ∧ True) ∧ True) ↔ _
    simp only [and_true, ih, trim_push, Stratifies]

theorem erase_holds (R : M → M → Prop) {n : ℕ} (p : H n) (v : ℕ → M) :
    (erase p).holds R v ↔ Realize R p (trim n v) := by
  induction p generalizing v with
  | falsum | equal | member => rfl
  | implies p q hp hq => exact imp_congr (hp v) (hq v)
  | all p ih =>
    change (¬ ∃ x, ¬(erase p).holds R (push x v)) ↔ _
    simp only [not_exists, not_not, ih, trim_push, Realize]

def pad {α : Type u} {n : ℕ} (x : α) (v : Fin n → α) (k : ℕ) : α :=
  if h : k < n then v ⟨k,h⟩ else x

theorem trim_pad {α : Type u} {n : ℕ} (x : α) (v : Fin n → α) :
    trim n (pad x v) = v := by
  funext i
  simp [trim, pad, i.isLt]

theorem ofDB [Nonempty M] (h : Model R) : Scheme R := by
  refine ⟨h.ext, ?_⟩
  rintro n p ⟨t, ht⟩ v
  obtain ⟨m⟩ := ‹Nonempty M›
  have typed : (erase p).Strat (pad 0 t) :=
    (erase_strat p _).mpr (by rw [trim_pad]; exact ht)
  obtain ⟨y, hy⟩ := h.comp (push m (pad m v)) (erase p) ⟨_, typed⟩ 0
  refine ⟨y, fun x => (hy x).trans ?_⟩
  have eu : Function.update (push m (pad m v)) 0 x = push x (pad m v) := by
    funext i
    cases i <;> simp [push, Function.update]
  rw [eu, erase_holds, trim_push, trim_pad]

/-- Every unbounded-index formula fits a finite context after a suitable
    reindexing. The two environments need agree only below the cutoff. -/
theorem pack (p : D) :
    ∃ m : ℕ, ∀ (n : ℕ) (ρ : ℕ → Fin n), ∃ q : H n,
      (∀ (t : ℕ → ℕ) (s : Fin n → ℕ), (∀ i < m, s (ρ i) = t i) →
        (Stratifies id q s ↔ p.Strat t)) ∧
      (∀ (R : M → M → Prop) (v : ℕ → M) (w : Fin n → M), (∀ i < m, w (ρ i) = v i) →
        (Realize R q w ↔ p.holds R v)) := by
  induction p with
  | bot => exact ⟨0, fun _ _ => ⟨.falsum, fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩⟩
  | eq i j =>
    refine ⟨max i j + 1, fun n ρ => ⟨.equal (ρ i) (ρ j), ?_, ?_⟩⟩
    · intro t s e
      change s (ρ i) = s (ρ j) ↔ t i = t j
      rw [e i (by omega), e j (by omega)]
    · intro R v w e
      change w (ρ i) = w (ρ j) ↔ v i = v j
      rw [e i (by omega), e j (by omega)]
  | mem i j =>
    refine ⟨max i j + 1, fun n ρ => ⟨.member (ρ i) (ρ j), ?_, ?_⟩⟩
    · intro t s e
      change s (ρ i) + 1 = s (ρ j) ↔ t j = t i + 1
      rw [e i (by omega), e j (by omega), eq_comm]
    · intro R v w e
      change R (w (ρ i)) (w (ρ j)) ↔ R (v i) (v j)
      rw [e i (by omega), e j (by omega)]
  | imp p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b, fun n ρ => ?_⟩
    obtain ⟨u, tu, hu⟩ := ha n ρ
    obtain ⟨v, tv, hv⟩ := hb n ρ
    exact ⟨.implies u v, fun t s e => and_congr (tu t s fun i h => e i (by omega))
      (tv t s fun i h => e i (by omega)),
      fun R x y e => imp_congr (hu R x y fun i h => e i (by omega))
      (hv R x y fun i h => e i (by omega))⟩
  | ex p hp =>
    obtain ⟨m, hm⟩ := hp
    refine ⟨m-1, fun n ρ => ?_⟩
    let r := push (0 : Fin (n+1)) (fun i => (ρ i).succ)
    obtain ⟨q,tq,hq⟩ := hm _ r
    refine ⟨q.exists_, ?_, ?_⟩
    · intro t s e
      change ((∃ k, Stratifies id q (extend k s) ∧ True) ∧ True) ↔
        (∃ k, p.Strat (push k t))
      simp only [and_true]
      refine exists_congr fun k => tq _ _ ?_
      intro i hi
      cases i with
      | zero => simp [extend, r, push]
      | succ j => simpa [extend, r, push] using e j (by omega)
    · intro R v w e
      rw [realize_exists]
      refine exists_congr fun x => hq R _ _ ?_
      intro i hi
      cases i with
      | zero => simp [extend, r, push]
      | succ j => simpa [extend, r, push] using e j (by omega)

def slot (m i j : ℕ) : Fin (m+1) :=
  if h : j < m then (if j = i then 0 else (⟨j,h⟩ : Fin m).succ) else 0

theorem plug {W : Type u} (m i : ℕ) (v : ℕ → W) (x : W) (j : ℕ) (hj : j < m) :
    extend x (trim m v) (slot m i j) = Function.update v i x j := by
  by_cases eq : j = i
  · subst j; simp [slot,hj,extend]
  · simp [slot,hj,eq,extend,trim,Function.update_of_ne eq]

theorem toDB (s : Scheme R) : Model R where
  ext := s.1
  comp := by
    rintro v p ⟨t,ht⟩ i
    obtain ⟨m,hm⟩ := pack (M := M) p
    obtain ⟨q,tq,hq⟩ := hm (m+1) (slot m i)
    have typed : Stratified q := by
      refine ⟨extend (t i) (trim m t), (tq _ _ (plug m i t (t i))).mpr ?_⟩
      simpa using ht
    obtain ⟨y,hy⟩ := s.2 m q typed (trim m v)
    exact ⟨y, fun x => (hy x).trans (hq R _ _ (plug m i v x))⟩

theorem inhabited (s : Scheme R) : Nonempty M := by
  obtain ⟨y,_⟩ := s.2 0 .falsum ⟨fun _ => 0,trivial⟩ Fin.elim0
  exact ⟨y⟩

theorem iff_db : Scheme R ↔ Nonempty M ∧ Model R :=
  ⟨fun s => ⟨inhabited s,toDB s⟩,fun ⟨h,m⟩ => @ofDB M R h m⟩

theorem equivalent (c : ℕ → M) :
    (∀ p ∈ Boffa.NewFoundations.theory,
       RelationalLogic.Holds (fun _ : Unit => R) c p) ↔ Model R :=
  (models c).trans ⟨toDB, fun m => @ofDB M R ⟨c 0⟩ m⟩

/-- Use Direct's actual model to discharge the Boffa project's own ConNF.
    This does not construct a cardinal-shifting automorphism. -/
theorem from_direct : Boffa.NewFoundations.ConNF := by
  obtain ⟨E,f,_,_,_,_,hd,_⟩ := Direct.end_to_end
  let S := fun x y => E 0 1 x (f y)
  exact RelationalLogic.consistent_of_model (fun _ : Unit => S) (fun _ => 0)
    ((equivalent (R := S) (fun _ => 0)).mpr hd)

/-- Reuse the Boffa build to rule out a refutation in Direct's calculus. -/
theorem from_shift (h : BoffaTheory.ConZF) : ¬ Derives [] .bot := by
  obtain ⟨N,_,S,c,hm⟩ := countable_model_of_conZF h
  letI : Nonempty N := ⟨c 0⟩
  exact ((equivalent (R := S) c).mp hm).consistent

/-- Negative control. A model predicate quantified over full assignments
    holds on the empty type, but the zero-parameter scheme cannot. -/
theorem empty_control (E : Empty → Empty → Prop) : Model E ∧ ¬ Scheme E := by
  refine ⟨⟨(fun x => nomatch x), (fun v => nomatch v 0)⟩,fun s => ?_⟩
  exact (inhabited s).elim (fun x => nomatch x)

#print axioms SameUniverse.from_direct
#print axioms SameUniverse.from_shift

end SameUniverse
