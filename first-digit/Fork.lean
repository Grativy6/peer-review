import Programs

/-!
A second test where EITHER first bit is accepted at the exact midpoint.
We use Kleene's recursion theorem from Mathlib, not an operational
assumption that one machine can wait indefinitely for another.
-/
namespace FirstDigit.Fork
open Nat.Partrec (Code)
open Nat.Partrec.Code

abbrev Extra := Packet × Option ℕ
def extra (c : Code) (n : ℕ) : Extra := (packet c n, evaln n c 0)
def mid (data : Extra) : ℚ :=
  if data.2 = some 0 then 1-center data.1 else center data.1
def low (p : Extra) := mid p - unit p.1.1 / 4
def high (p : Extra) := mid p + unit p.1.1 / 4
noncomputable def value (c : Code) : ℚ := by
  classical
  exact if (0:ℕ) ∈ eval c 0 then 1-target c else target c

def Presents (d c : Code) :=
  ∀ n, eval d n = Part.some (Encodable.encode (extra c n))

theorem equipped : ∃ f : Code → Code, Computable f ∧ ∀ c, Presents (f c) c := by
  have hp : Primrec (fun p : Code × ℕ => packet p.1 p.2) :=
    Primrec.snd.pair ((seen_prim.comp .fst .snd).pair (first_prim.comp .fst .snd))
  have he : Primrec (fun p : Code × ℕ => extra p.1 p.2) :=
    hp.pair (primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))
  let recode := fun n : ℕ => (Denumerable.ofNat Code n.unpair.1, n.unpair.2)
  have hr : Primrec recode :=
    ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)).pair
      (Primrec.snd.comp Primrec.unpair)
  have gen := (Primrec.encode.comp (he.comp hr)).to_comp
  obtain ⟨g,hg⟩ := exists_code.mp (Partrec.nat_iff.mp gen.partrec)
  refine ⟨fun c => curry g (Encodable.encode c),
    (primrec₂_curry.comp (Primrec.const g) Primrec.encode).to_comp,?_⟩
  intro c n
  rw [eval_curry,hg]
  simp [recode,Denumerable.ofNat_encode]

theorem mirror_rule (c : Code) (n : ℕ) :
    ((0:ℕ) ∈ eval c 0 →
      low (extra c n) = 1-hi (packet c n) ∧ high (extra c n) = 1-lo (packet c n)) ∧
    ((0:ℕ) ∉ eval c 0 →
      low (extra c n) = lo (packet c n) ∧ high (extra c n) = hi (packet c n)) := by
  have hmid (h : (0:ℕ) ∈ eval c 0) : mid (extra c n) = 1-center (packet c n) := by
    cases he : evaln n c 0 with
    | none => simp [mid,extra,center,packet,seen,he]; norm_num
    | some v =>
      have hv : v ∈ eval c 0 := evaln_sound (k:=n) he
      have eq := Part.mem_unique hv h
      simp [mid,extra,he,eq]
  constructor
  · intro h
    unfold low high hi lo
    rw [hmid h]
    simp only [extra]
    constructor <;> ring
  · intro h
    have hv : evaln n c 0 ≠ some 0 := fun eq => h (evaln_sound (k:=n) eq)
    simp [low,high,mid,extra,hv,lo,hi]

theorem valid (c : Code) (n : ℕ) :
    low (extra c n) < low (extra c (n+1)) ∧
    low (extra c (n+1)) < high (extra c (n+1)) ∧
    high (extra c (n+1)) < high (extra c n) ∧
    high (extra c n) - low (extra c n) < unit n ∧
    low (extra c n) < value c ∧ value c < high (extra c n) := by
  have ⟨h1,h2,h3,h4⟩ := nested c n
  have ⟨h5,h6⟩ := inside c n
  by_cases h : (0 : ℕ) ∈ eval c 0
  · obtain ⟨a,b⟩ := (mirror_rule c n).1 h
    obtain ⟨d,e⟩ := (mirror_rule c (n+1)).1 h
    rw [a,b,d,e,value,if_pos h]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · obtain ⟨a,b⟩ := (mirror_rule c n).2 h
    obtain ⟨d,e⟩ := (mirror_rule c (n+1)).2 h
    rw [a,b,d,e,value,if_neg h]
    exact ⟨h1,h2,h3,h4,h5,h6⟩

theorem proper (c : Code) : 0 < value c ∧ value c < 1 := by
  have h := valid c 0
  have hm : mid (extra c 0) = 1/2 := by
    norm_num [mid,extra,center,packet,seen,evaln]
  have lo0 : low (extra c 0) = 1/4 := by
    rw [low,hm];norm_num [extra,packet,unit]
  have hi0 : high (extra c 0) = 3/4 := by
    rw [high,hm];norm_num [extra,packet,unit]
  have hl := h.2.2.2.2.1
  have hh := h.2.2.2.2.2
  constructor <;> linarith

/-- Even allow any nonzero reply to designate the right half. -/
def Fits (x : ℚ) (i : ℕ) : Prop :=
  (i=0 → x ≤ 1/2) ∧ (i≠0 → 1/2 ≤ x)

theorem no_flexible_reader :
    ¬ ∃ read : Code →. ℕ, Partrec read ∧
      ∀ c d, Presents d c → ∃ i, read d = Part.some i ∧ Fits (value c) i := by
  rintro ⟨read,hr,ok⟩
  obtain ⟨f,hf,gen⟩ := equipped
  have ht : Partrec₂ (fun c : Code => fun _ : ℕ => read (f c)) :=
    (hr.comp hf).comp Computable.fst
  obtain ⟨c,hc⟩ := fixed_point₂ ht
  obtain ⟨i,hi,ans⟩ := ok c (f c) (gen c)
  have mem : i ∈ eval c 0 := Part.eq_some_iff.mp ((congrFun hc 0).trans hi)
  have below := (first_bit c).mpr (Part.dom_iff_mem.mpr ⟨i,mem⟩)
  by_cases h : i = 0
  · subst i
    have h0 := ans.1 rfl
    rw [value,if_pos mem] at h0
    linarith
  · have h1 := ans.2 h
    have ne : (0:ℕ) ∉ eval c 0 := fun m => h (Part.mem_unique mem m)
    rw [value,if_neg ne] at h1
    linarith

/-- The converter may return another program instead of the first bit.
Only its behavior on valid inputs, and only that output's first bit, matter. -/
theorem no_flexible_compiler :
    ¬ ∃ convert : Code →. Code, Partrec convert ∧
      ∀ c d, Presents d c → ∃ out i,
        convert d = Part.some out ∧ eval out 0 = Part.some i ∧ Fits (value c) i := by
  rintro ⟨convert,h,ok⟩
  apply no_flexible_reader
  refine ⟨fun d => (convert d).bind (fun out => eval out 0),
    h.bind (g:=fun _ out => eval out 0) (eval_part.comp Computable.snd (Computable.const 0)), ?_⟩
  intro c d pres
  obtain ⟨out,i,ho,hi,fit⟩ := ok c d pres
  refine ⟨i,?_,fit⟩
  exact (congrArg (fun p : Part Code => p.bind (fun o => eval o 0)) ho).trans
    ((Part.bind_some out (fun o => eval o 0)).trans hi)

#print axioms equipped
#print axioms mirror_rule
#print axioms valid
#print axioms proper
#print axioms no_flexible_reader
#print axioms no_flexible_compiler
end FirstDigit.Fork
