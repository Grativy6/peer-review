import FirstFlash

namespace FirstFlash.Path
noncomputable section

/-- Construct nonnegative end weights with prescribed sum and squared difference. -/
private theorem ends (S B q : ℝ) (hs : 0 ≤ S)
    (lo : B^2 ≤ q) (hi : q ≤ B^2 + S^2) :
    ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ a+c=S ∧ B^2+(a-c)^2=q := by
  let g := Real.sqrt (q-B^2)
  have pos : 0 ≤ g := Real.sqrt_nonneg _
  have sq : g^2 = q-B^2 := Real.sq_sqrt (by linarith)
  have h : g ≤ S := by nlinarith
  refine ⟨(S+g)/2,(S-g)/2,by linarith,by linarith,by ring,?_⟩
  rw [show (S+g)/2 - (S-g)/2 = g by ring, sq]
  ring

/-- Two compatible paths can disagree on an isolated flash exactly here.
    Equality at the upper endpoint registers as a hit. -/
theorem ambiguity (L H q : ℝ) (hL : 0 ≤ L) (ord : L ≤ H) :
    (∃ p u : Path, p.Fits L H q ∧ u.Fits L H q ∧ p.hit ∧ ¬u.hit) ↔
      L < H ∧ H^2 ≤ q ∧ q < 2*L^2 := by
  constructor
  · rintro ⟨p,u,hp,hu,yes,no⟩
    rw [read_sign hu, not_or, not_le, not_le] at no
    have hlt : L < H := by
      have h := hu.half
      rw [abs_of_pos no.1] at h
      linarith [no.1]
    have neg : p.alt ≤ 0 := ((read_sign hp).mp yes).resolve_right (not_le.mpr no.2)
    have eq : p.b = H := by
      rcases order hp with lo|hi
      · unfold alt at neg
        linarith [lo.1,lo.2]
      · exact hi.1
    refine ⟨hlt,?_,no.2⟩
    rw [← hp.quarter, quad, eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rintro ⟨hlt,hmin,hmax⟩
    have hH := hL.trans ord
    have sq : L^2 ≤ H^2 := by nlinarith
    obtain ⟨a,c,ha,hc,ac,aq⟩ := ends L H q hL hmin (by linarith)
    obtain ⟨d,f,hd,hf,df,dq⟩ := ends H L q hH (by linarith) (by linarith)
    let p : Path := ⟨a,H,c⟩
    let u : Path := ⟨d,L,f⟩
    have pp : p.alt = L-H := by dsimp [alt,p]; linarith
    have uu : u.alt = H-L := by dsimp [alt,u]; linarith
    have hp : p.Fits L H q :=
      ⟨⟨ha,hH,hc⟩,by dsimp [dc,p]; linarith,
       by rw [pp, abs_of_neg (by linarith)]; ring,aq⟩
    have hu : u.Fits L H q :=
      ⟨⟨hd,hL,hf⟩,by dsimp [dc,u]; linarith,
       by rw [uu, abs_of_pos (by linarith)],dq⟩
    refine ⟨p,u,hp,hu,(read_sign hp).mpr (.inl (by linarith)),?_⟩
    rw [read_sign hu, uu]
    push Not
    constructor <;> linarith

def forward : Path := ⟨1,4,4⟩
def middle : Path := ⟨2,5,2⟩
def reversed : Path := ⟨4,4,1⟩

theorem examples :
    forward.Fits 4 5 25 ∧ middle.Fits 4 5 25 ∧ reversed.Fits 4 5 25 ∧
    ¬forward.hit ∧ middle.hit ∧ ¬reversed.hit := by
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    norm_num [forward,middle,reversed,valid,dc,alt,quad,hit]

theorem classify (p : Path) (h : p.Fits 4 5 25) :
    p = forward ∨ p = middle ∨ p = reversed := by
  rcases p with ⟨a,b,c⟩
  have hq := h.quarter
  rcases order h with lo|hi
  · obtain ⟨rfl',sum⟩ := lo
    change b=4 at rfl'
    change a+c=5 at sum
    subst b
    change (4:ℝ)^2+(a-c)^2=25 at hq
    have sq : (a-c-3)*(a-c+3) = 0 := by nlinarith
    rcases mul_eq_zero.mp sq with u|u
    · exact .inr (.inr (by rw [show a=4 by linarith, show c=1 by linarith];rfl))
    · exact .inl (by rw [show a=1 by linarith, show c=4 by linarith];rfl)
  · obtain ⟨eq,sum⟩ := hi
    change b=5 at eq
    change a+c=4 at sum
    subst b
    change (5:ℝ)^2+(a-c)^2=25 at hq
    have z : a=c := by apply sub_eq_zero.mp; apply sq_eq_zero_iff.mp; linarith
    exact .inr (.inl (by rw [show a=2 by linarith, show c=2 by linarith];rfl))

theorem no_magnitude_reader :
    ¬ ∃ read : (ℝ → ℝ) → Prop, ∀ p : Path, p.Fits 4 5 25 → (read p.power ↔ p.hit) := by
  rintro ⟨read,ok⟩
  obtain ⟨ha,hb,_,miss,yes,_⟩ := examples
  have same : forward.power = middle.power := funext fun x => (sweep ha x).trans (sweep hb x).symm
  apply miss
  apply (ok forward ha).mp
  rw [same]
  exact (ok middle hb).mpr yes

end
end FirstFlash.Path
