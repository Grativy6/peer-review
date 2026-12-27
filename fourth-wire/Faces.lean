import Majority

/-! Matching the four full three-coordinate marginal tables. The
alternating perturbation is the n=4 instance of Natarajan, Ramachandra
and Tan, arXiv:2211.01596v1, Lemma 3 and Corollary 4. Here we compare
arbitrary reference tables, with no independence needed for the lemma. -/
noncomputable section
namespace Voter

structure Same (s w : Table) : Prop where
  hideA : ∀ b c v, s false b c v + s true b c v = w false b c v + w true b c v
  hideB : ∀ a c v, s a false c v + s a true c v = w a false c v + w a true c v
  hideC : ∀ a b v, s a b false v + s a b true v = w a b false v + w a b true v
  hideV : ∀ a b c, s a b c false + s a b c true = w a b c false + w a b c true

def parity (a b c v : Bool) : Bool := (a ^^ b) ^^ (c ^^ v)
def alt (a b c v : Bool) : ℝ := if parity a b c v then -1 else 1
def shift (w : Table) (t : ℝ) : Table := fun a b c v => w a b c v + alt a b c v*t

theorem same_shift (w : Table) (t : ℝ) : Same (shift w t) w := by
  constructor <;> intro a b c <;> cases a <;> cases b <;> cases c <;>
    norm_num [shift,alt,parity] <;> ring

theorem Same.total_eq {s w : Table} (h : Same s w) : total s = total w := by
  simp only [total,h.hideV]

theorem Same.classify {s w : Table} (h : Same s w) :
    s = shift w (s true true true true - w true true true true) := by
  let z := shift w (s true true true true - w true true true true)
  have hs := same_shift w (s true true true true - w true true true true)
  change Same z w at hs
  have eq : s true true true true = z true true true true := by
    norm_num [z,shift,alt,parity]
  have va (a) : s a true true true = z a true true true := by
    cases a
    · linarith [h.hideA true true true,hs.hideA true true true]
    · exact eq
  have vb (a b) : s a b true true = z a b true true := by
    cases b
    · linarith [h.hideB a true true,hs.hideB a true true,va a]
    · exact va a
  have vc (a b c) : s a b c true = z a b c true := by
    cases c
    · linarith [h.hideC a b true,hs.hideC a b true,vb a b]
    · exact vb a b
  change s = z
  funext a b c v
  cases v
  · linarith [h.hideV a b c,hs.hideV a b c,vc a b c]
  · exact vc a b c

theorem effect (w : Table) (t : ℝ) : risk (shift w t) = risk w + 4*t := by
  norm_num [risk,total,shift,alt,wrong,parity,vote]
  ring

theorem Same.error {s w : Table} (h : Same s w) :
    risk s = risk w + 4*(s true true true true - w true true true true) :=
  (congrArg risk h.classify).trans (effect ..)

theorem Same.repair {s w : Table} (h : Same s w) :
    risk s = risk w ↔ s true true true true = w true true true true := by
  constructor <;> intro a <;> linarith [h.error]

theorem Same.identify {s w : Table} (h : Same s w) (e : risk s = risk w) : s = w := by
  have k := h.repair.mp e
  have q := h.classify
  rw [k,sub_self] at q
  exact q.trans (by funext a b c v; simp [shift])

theorem Same.trans {a b c : Table} (h : Same a b) (h' : Same b c) : Same a c :=
  ⟨fun x y z => (h.hideA x y z).trans (h'.hideA x y z),
   fun x y z => (h.hideB x y z).trans (h'.hideB x y z),
   fun x y z => (h.hideC x y z).trans (h'.hideC x y z),
   fun x y z => (h.hideV x y z).trans (h'.hideV x y z)⟩

theorem Same.symm {a b : Table} (h : Same a b) : Same b a :=
  ⟨fun x y z => (h.hideA x y z).symm, fun x y z => (h.hideB x y z).symm,
   fun x y z => (h.hideC x y z).symm, fun x y z => (h.hideV x y z).symm⟩

#print axioms same_shift
#print axioms Same.total_eq
#print axioms Same.classify
#print axioms effect
#print axioms Same.error
#print axioms Same.repair
#print axioms Same.identify
end Voter
