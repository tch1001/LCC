/- Block copies in expanded code. -/
import LCC.ARM.ExpandedArith
import LCC.ARM.Events

namespace LCC.ARM.Expanded
open Asm Asmexpand Preg Ireg Asmgen Instruction ShiftOp

/-! ## A copy in parts -/

/-- What is left to copy. -/
structure Job (m : Mem) (bd : Block) (od : Int) (bs : Block) (os : Int) (n : Nat) (m' : Mem) : Prop where
  bytes : ∃ l, Mem.loadbytes m bs os n = some l ∧ Mem.storebytes m bd od l = some m'
  apart : bs ≠ bd ∨ os = od ∨ os + n ≤ od ∨ od + n ≤ os

/-- The memories are the same for programs. -/
def Alike (m m' : Mem) : Prop := ∀ a, Extends a m → Extends a m'

theorem Alike.refl (m : Mem) : Alike m m := fun _ h => h

variable [Offsets] [Caller] {cfg : Config} {te xe : Genv Asm.Fundef} {fb : Block} {f xf : Function} {rs rs' : Regset}
  {m m' m₁ : Mem} {c k x : Code} {i : Instruction} {n j w : Nat} {bs bd : Block} {os od : Int}

theorem store_nothing (h : Mem.storebytes m bd od [] = some m') : Alike m' m := by
  intro a x
  have cells : ∀ b, PMap.get b m'.mem_contents = PMap.get b m.mem_contents := by
    intro b
    rw [Mem.storebytes_mem_contents _ _ _ _ _ h,PMap.gsspec]
    split
    next e => rw [e]; rfl
    next => rfl
  have acc := Mem.storebytes_access _ _ _ _ _ h
  have nxt := Mem.nextblock_storebytes _ _ _ _ _ h
  have perm : ∀ {b o kd p}, Mem.perm m' b o kd p ↔ Mem.perm m b o kd p := by
    intro b o kd p; simp only [Mem.perm,acc]
  refine ⟨⟨x.bytes.mext_next.trans nxt,⟨?_,x.bytes.mext_inj.mi_align,?_⟩,?_⟩,x.permissions.trans acc⟩
  · intro b₁ b₂ d o kd p e hp
    exact perm.mp (x.bytes.mext_inj.mi_perm b₁ b₂ d o kd p e hp)
  · intro b₁ o b₂ d e hp
    rw [← cells]; exact x.bytes.mext_inj.mi_memval b₁ o b₂ d e hp
  · intro b o kd p hp
    exact x.bytes.mext_perm_inv b o kd p (perm.mpr hp)

theorem Job.done (h : Job m bd od bs os 0 m') : Alike m' m := by
  obtain ⟨l,hl,hs⟩ := h.bytes
  have len := Mem.loadbytes_length _ _ _ _ _ hl
  have : l = [] := List.length_eq_zero_iff.mp (by simpa using len)
  subst this
  exact store_nothing hs

theorem Job.split (h : Job m bd od bs os n m') (le : w ≤ n) :
    ∃ l m₁, Mem.loadbytes m bs os w = some l ∧ Mem.storebytes m bd od l = some m₁ ∧
      Job m₁ bd (od+w) bs (os+w) (n-w) m' := by
  obtain ⟨l,hl,hs⟩ := h.bytes
  rw [show (n : Int) = (w : Int) + ((n-w : Nat) : Int) by omega] at hl
  obtain ⟨l₁,l₂,h₁,h₂,rfl⟩ := Mem.loadbytes_split _ _ _ _ _ _ hl (by omega) (by omega)
  have len₁ : (l₁.length : Int) = w := by
    have := Mem.loadbytes_length _ _ _ _ _ h₁
    rw [this]; simp
  obtain ⟨m₁,s₁,s₂⟩ := Mem.storebytes_split _ _ _ _ _ _ hs
  rw [len₁] at s₂
  refine ⟨l₁,m₁,h₁,s₁,⟨l₂,?_,s₂⟩,?_⟩
  · rw [Mem.loadbytes_storebytes_other _ _ _ _ _ s₁ _ _ _ (by omega) (by
      rw [len₁]
      rcases h.apart with a|a|a|a
      · exact .inl a
      · exact .inr (.inr (by omega))
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega)))]
    exact h₂
  · rcases h.apart with a|a|a|a
    · exact .inl a
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl (by omega)))
    · exact .inr (.inr (.inr (by omega)))

/-- An address that `n` bytes follow. -/
def Points (v : Val) (b : Block) (o : Int) (n : Nat) : Prop :=
  ∃ p, v = Vptr b p ∧ (0 < n → I32.unsigned p = o ∧ o + n ≤ I32.modulus)

theorem Points.next {v : Val} {b : Block} {o : Int} (h : Points v b o n) (lt : w < n) :
    ∃ p, v = Vptr b p ∧ I32.unsigned p = o ∧ I32.unsigned (I32.add p (I32.repr w)) = o + w ∧ o + n ≤ I32.modulus := by
  obtain ⟨p,rfl,h⟩ := h
  obtain ⟨e,le⟩ := h (by omega)
  refine ⟨p,rfl,e,?_,le⟩
  have r := (I32.unsigned_range p).1
  have small : I32.unsigned (I32.repr w) = w := I32.unsigned_repr _ (by omega) (by
    simp only [I32.max_unsigned]; simp only [I32.modulus] at le; omega)
  rw [I32.add_unsigned,small,e]
  exact I32.unsigned_repr _ (by omega) (by
    simp only [I32.max_unsigned]; simp only [I32.modulus] at le; omega)

theorem Points.step {v : Val} {b : Block} {o : Int} (h : Points v b o n) (le : w ≤ n) :
    Points (Val.add v (Vint (I32.repr w))) b (o+w) (n-w) := by
  by_cases lt : w < n
  · obtain ⟨p,rfl,e,e',bound⟩ := h.next lt
    exact ⟨_,rfl,fun _ => ⟨e',by omega⟩⟩
  · obtain ⟨p,rfl,_⟩ := h
    exact ⟨_,rfl,fun h => by omega⟩

private theorem copy_bytes {dst src : Val} (hw : w ∈ [1,2,4,8]) (hd : Points dst bd od n) (hs : Points src bs os n)
    (le : w ≤ n) (ad : copyAlign w ∣ od ∧ copyAlign w ∣ os) {l : List Memval}
    (h₁ : Mem.loadbytes m bs os w = some l) (h₂ : Mem.storebytes m bd od l = some m₁) :
    copyBytes w dst src m = some m₁ := by
  have pos : 0 < n := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    omega
  obtain ⟨p,rfl,hd⟩ := hd
  obtain ⟨q,rfl,hs⟩ := hs
  obtain ⟨ep,bp⟩ := hd pos
  obtain ⟨eq,bq⟩ := hs pos
  unfold copyBytes
  dsimp only
  rw [ep,eq,if_pos ⟨hw,⟨ad.1,by omega⟩,ad.2,by omega⟩,h₁]
  exact h₂

/-! ## Small copies -/

private theorem add_add (v : Val) (a b : Int32) : Val.add (Val.add v (Vint a)) (Vint b) = Val.add v (Vint (a+b)) := by
  cases v <;> simp only [Val.add,I32.add,BitVec.add_assoc]

/-- The registers of the source program apart from the scratch registers. -/
def Kept (rs rs' : Regset) : Prop :=
  ∀ q, if_preg q = true → q ≠ IR IR14 → q ≠ FR .FR7 → rs' q = rs q

private theorem copy_step (H : Here cfg te xe fb f xf) {s d : Ireg} {a b : Int32} (hw : w ∈ [1,2,4,8])
    (nd : d ≠ IR14) (at₀ : At xf fb n rs (Pcopy w s a d b :: k))
    (e : copyBytes w (Val.add (rs (IR d)) (Vint b)) (Val.add (rs (IR s)) (Vint a)) m = some m₁) :
    ∃ rs', Seg cfg xe 1 rs m rs' m₁ ∧ At xf fb (n+1) rs' k ∧ Kept rs rs' := by
  obtain ⟨seg,at₁⟩ := at₀.extra H (m := m) (m' := m₁) (out := Asm.set rs (copyScratch w) Vundef)
    (fun _ => rfl) rfl rfl (by
      change copyFixed w s a d b rs m = _
      rw [copyFixed,if_neg nd,e]; rfl) (by
      unfold copyScratch; split <;> simp)
  refine ⟨_,seg,at₁,fun q ok h₁ h₂ => ?_⟩
  have : q ≠ copyScratch w := by unfold copyScratch; split <;> assumption
  cases q <;> first | (cases ok; done) | exact set_other _ _ _ _ this

theorem small_run (H : Here cfg te xe fb f xf) {al : Nat} {s d : Ireg} (ns : s ≠ IR14) (nd : d ≠ IR14)
    {l : Nat} : ∀ {a b : Int32} {rs : Regset} {m : Mem} {n : Nat} {od os : Int}, Job m bd od bs os l m' →
    Points (Val.add (rs (IR d)) (Vint b)) bd od l → Points (Val.add (rs (IR s)) (Vint a)) bs os l →
    (4 ≤ l → 4 ≤ al → (4:Int) ∣ od ∧ (4:Int) ∣ os) → (2 ≤ l → 2 ≤ al → (2:Int) ∣ od ∧ (2:Int) ∣ os) →
    At xf fb n rs (Inline.smallCopy al s d a b l ++ k) →
    ∃ rs' m₁, Seg cfg xe (Inline.smallCopy al s d a b l).length rs m rs' m₁ ∧
      At xf fb (n + (Inline.smallCopy al s d a b l).length) rs' k ∧ Alike m' m₁ ∧ Kept rs rs' := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
  intro a b rs m n od os job pd ps a4 a2 at₀
  have go : ∀ w : Nat, w ∈ [1,2,4,8] → w ≤ l → 0 < w → (copyAlign w ∣ od ∧ copyAlign w ∣ os) →
      (4 ≤ l-w → 4 ≤ al → (4:Int) ∣ od+w ∧ (4:Int) ∣ os+w) → (2 ≤ l-w → 2 ≤ al → (2:Int) ∣ od+w ∧ (2:Int) ∣ os+w) →
      At xf fb n rs (Pcopy w s a d b :: Inline.smallCopy al s d (a+I32.repr w) (b+I32.repr w) (l-w) ++ k) →
      ∃ rs' m₁, Seg cfg xe (Pcopy w s a d b :: Inline.smallCopy al s d (a+I32.repr w) (b+I32.repr w) (l-w)).length rs m rs' m₁ ∧
        At xf fb (n + (Pcopy w s a d b :: Inline.smallCopy al s d (a+I32.repr w) (b+I32.repr w) (l-w)).length) rs' k ∧
        Alike m' m₁ ∧ Kept rs rs' := by
    intro w hw le pos ad b4 b2 at₀
    obtain ⟨bytes,m₁,h₁,h₂,job'⟩ := job.split le
    obtain ⟨r₁,s₁,at₁,k₁⟩ := copy_step H hw nd at₀ (copy_bytes hw pd ps le ad h₁ h₂)
    have pd' := pd.step le
    have ps' := ps.step le
    rw [add_add,← k₁ (IR d) rfl (by simpa using nd) (by simp)] at pd'
    rw [add_add,← k₁ (IR s) rfl (by simpa using ns) (by simp)] at ps'
    obtain ⟨r₂,m₂,s₂,at₂,same,k₂⟩ := ih (l-w) (by omega) job' pd' ps' b4 b2 at₁
    refine ⟨r₂,m₂,?_,?_,same,fun q a b c => (k₂ q a b c).trans (k₁ q a b c)⟩
    · rw [List.length_cons,Nat.add_comm]; exact s₁.trans s₂
    · rw [List.length_cons,show n + ((Inline.smallCopy al s d (a+I32.repr w) (b+I32.repr w) (l-w)).length + 1) =
        n + 1 + (Inline.smallCopy al s d (a+I32.repr w) (b+I32.repr w) (l-w)).length by omega]
      exact at₂
  rw [Inline.smallCopy] at at₀ ⊢
  split at at₀
  next h =>
    rw [dif_pos h]
    exact go 8 (by simp) h.1 (by omega) (a4 (by omega) h.2) (by intro _ _; have := a4 (by omega) h.2; omega)
      (by intro _ _; have := a4 (by omega) h.2; omega) at₀
  next h₈ =>
  rw [dif_neg h₈]
  split at at₀
  next h =>
    rw [dif_pos h]
    exact go 4 (by simp) h.1 (by omega) (a4 (by omega) h.2) (by intro _ _; omega)
      (by intro _ _; have := a4 (by omega) h.2; omega) at₀
  next h₄ =>
  rw [dif_neg h₄]
  split at at₀
  next h =>
    rw [dif_pos h]
    exact go 2 (by simp) h.1 (by omega) (a2 h.1 h.2) (by intro _ _; omega)
      (by intro _ _; have := a2 h.1 h.2; omega) at₀
  next h₂ =>
  rw [dif_neg h₂]
  split at at₀
  next h =>
    rw [dif_pos h]
    exact go 1 (by simp) h (by omega) ⟨Int.one_dvd _,Int.one_dvd _⟩ (by intro _ _; omega) (by intro _ _; omega) at₀
  next h₁ =>
    rw [dif_neg h₁]
    have : l = 0 := by omega
    subst this
    exact ⟨rs,m,.refl _ _,at₀,job.done,fun _ _ _ _ => rfl⟩

/-! ## The loop -/

private theorem exec_bne {l : Pos} : exec_expanded cfg xf (Pbne l) rs m =
    (eval_testcond .TCne rs).bind fun t => if t then goto_label xf l rs m else some ⟨nextinstr rs,m⟩ := rfl

private theorem loop_step (H : Here cfg te xe fb f xf) {s d : Ireg}
    (ne : s ≠ d ∧ s ≠ IR12 ∧ s ≠ IR14 ∧ d ≠ IR12 ∧ d ≠ IR14) (at₀ : At xf fb n rs (Pcopy_p w s d :: k))
    (e : copyBytes w (rs (IR d)) (rs (IR s)) m = some m₁) :
    ∃ rs', Seg cfg xe 1 rs m rs' m₁ ∧ At xf fb (n+1) rs' k ∧
      rs' (IR s) = Val.add (rs (IR s)) (Vint (I32.repr w)) ∧ rs' (IR d) = Val.add (rs (IR d)) (Vint (I32.repr w)) ∧
      rs' (IR IR14) = Val.sub (rs (IR IR14)) (Vint 1) ∧
      rs' (CR .CZ) = Val.cmpu (fun _ _ => false) .Ceq (rs (IR IR14)) (Vint 1) ∧
      ∀ q, if_preg q = true → q ≠ IR IR14 → q ≠ IR IR12 → q ≠ IR s → q ≠ IR d → rs' q = rs q := by
  obtain ⟨sd,s12,s14,d12,d14⟩ := ne
  have guard : ¬ (s = d ∨ s ∈ [IR12,IR14] ∨ d ∈ [IR12,IR14]) := by simp [sd,s12,s14,d12,d14]
  generalize hv : Val.add (rs (IR s)) (Vint (I32.repr w)) = vs
  generalize hd : Val.add (rs (IR d)) (Vint (I32.repr w)) = vd
  obtain ⟨seg,at₁⟩ := at₀.extra H (m := m) (m' := m₁)
    (out := Asm.set (Asm.set (Asm.set (Asm.set (subFlags rs (rs (IR IR14)) (Vint 1)) (IR IR14)
      (Val.sub (rs (IR IR14)) (Vint 1))) (IR IR12) Vundef) (IR s) vs) (IR d) vd)
    (fun _ => rfl) rfl rfl (by
      subst hv hd
      change copyPost w s d rs m = _
      rw [copyPost,if_neg guard,e]; rfl) (by simp)
  refine ⟨_,seg,at₁,?_,?_,?_,?_,?_⟩
  · rw [next_ir,set_other _ _ _ _ (by simpa using sd),set_same]
  · rw [next_ir,set_same]
  · rw [next_ir,set_other _ _ _ _ (by simpa using d14.symm),set_other _ _ _ _ (by simpa using s14.symm),
      set_other _ _ _ _ (by simp),set_same]
  · rfl
  · intro q ok a b c d
    cases q <;> first
      | (cases ok; done)
      | (simp only [next_ir,next_fr]
         rw [set_other _ _ _ _ d,set_other _ _ _ _ c,set_other _ _ _ _ b,set_other _ _ _ _ a]; rfl)

theorem loop_run (H : Here cfg te xe fb f xf) {s d : Ireg} {l : Pos}
    (ne : s ≠ d ∧ s ≠ IR12 ∧ s ≠ IR14 ∧ d ≠ IR12 ∧ d ≠ IR14) (hw : w ∈ [1,2,4]) {n : Nat}
    (lab : label_pos l 0 xf.fn_code = some n) (c : Nat) :
    ∀ {rs : Regset} {m : Mem} {od os : Int}, ((c+1 : Nat) : Int) ≤ I32.max_unsigned →
    Job m bd od bs os ((c+1)*w) m' → rs (IR IR14) = Vint (I32.repr ((c+1 : Nat) : Int)) →
    Points (rs (IR d)) bd od ((c+1)*w) → Points (rs (IR s)) bs os ((c+1)*w) → ((w:Int) ∣ od ∧ (w:Int) ∣ os) →
    At xf fb n rs (Pcopy_p w s d :: Pbne l :: k) →
    ∃ j rs' m₁, Seg cfg xe j rs m rs' m₁ ∧ At xf fb (n+2) rs' k ∧ Alike m' m₁ ∧
      ∀ q, if_preg q = true → q ≠ IR IR14 → q ≠ IR IR12 → q ≠ IR s → q ≠ IR d → rs' q = rs q := by
  have hw8 : w ∈ [1,2,4,8] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw ⊢; omega
  have wa : copyAlign w = w := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    unfold copyAlign; rw [if_neg (by omega)]
  have wp : 0 < w := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hw; omega
  induction c with
  | zero =>
    intro rs m od os _ job cnt pd ps ad at₀
    rw [Nat.zero_add,Nat.one_mul] at job pd ps
    obtain ⟨bytes,m₁,h₁,h₂,job'⟩ := job.split (Nat.le_refl w)
    obtain ⟨r₁,s₁,at₁,_,_,_,z,k₁⟩ := loop_step H ne at₀
      (copy_bytes hw8 pd ps (Nat.le_refl w) (by rwa [wa]) h₁ h₂)
    rw [cnt] at z
    have test : eval_testcond .TCne r₁ = some false := by
      simp only [eval_testcond,z]; decide
    obtain ⟨s₂,at₂⟩ := at₁.extra H (m := m₁) (m' := m₁) (out := r₁) (fun _ => rfl) rfl rfl
      (by rw [exec_bne,test]; rfl) rfl
    rw [Nat.sub_self] at job'
    refine ⟨_,_,m₁,s₁.trans s₂,at₂,job'.done,fun q ok a b c d => ?_⟩
    rw [← k₁ q ok a b c d]
    cases q <;> first | (cases ok; done) | rfl
  | succ c ih =>
    intro rs m od os small job cnt pd ps ad at₀
    have le : w ≤ (c+1+1)*w := by rw [Nat.succ_mul]; omega
    have rest : (c+1+1)*w - w = (c+1)*w := by rw [Nat.succ_mul (c+1)]; omega
    obtain ⟨bytes,m₁,h₁,h₂,job'⟩ := job.split le
    obtain ⟨r₁,s₁,at₁,es,ed,ec,z,k₁⟩ := loop_step H ne at₀
      (copy_bytes hw8 pd ps le (by rwa [wa]) h₁ h₂)
    have pd' := pd.step le
    have ps' := ps.step le
    rw [rest] at job' pd' ps'
    rw [← ed] at pd'
    rw [← es] at ps'
    have u : I32.unsigned (I32.repr ((c+1+1 : Nat) : Int)) = ((c+1+1 : Nat) : Int) := I32.unsigned_repr _ (by omega) small
    have cnt' : r₁ (IR IR14) = Vint (I32.repr ((c+1 : Nat) : Int)) := by
      rw [ec,cnt]
      change Vint (I32.repr _ - 1) = _
      congr 1
      unfold I32.repr
      rw [show ((c+1+1 : Nat) : Int) = ((c+1 : Nat) : Int) + 1 by omega,BitVec.ofInt_add]
      exact BitVec.add_sub_cancel _ _
    rw [cnt] at z
    have test : eval_testcond .TCne r₁ = some true := by
      have : Val.cmpu (fun _ _ => false) .Ceq (Vint (I32.repr ((c+1+1 : Nat) : Int))) (Vint 1) = Vint 0 := by
        have ne : I32.eq (I32.repr ((c+1+1 : Nat) : Int)) 1 = false := by
          have : I32.repr ((c+1+1 : Nat) : Int) ≠ 1 := by
            intro e
            rw [e] at u
            have : I32.unsigned (1 : Int32) = 1 := by decide
            omega
          simpa [I32.eq] using this
        simp only [Val.cmpu,Val.cmpu_bool,I32.cmpu,ne]; rfl
      simp only [eval_testcond,z,this]; decide
    have small' := H.layout.small
    have jump : exec_expanded cfg xf (Pbne l) r₁ m₁ = some ⟨set r₁ PC (Vptr fb (I32.repr n)),m₁⟩ := by
      rw [exec_bne,test]
      change goto_label xf l r₁ m₁ = _
      simp only [goto_label,lab,at₁.pc]; rfl
    have s₂ : Seg cfg xe 1 r₁ m₁ (set r₁ PC (Vptr fb (I32.repr n))) m₁ :=
      at₁.step H rfl fun odd => ⟨fun _ => Vundef,exec_only (cfg := cfg) (xe := xe) (r := ⟨r₁,odd⟩) rfl rfl rfl jump⟩
    obtain ⟨j,r₂,m₂,s₃,at₂,same,k₂⟩ := ih (rs := set r₁ PC (Vptr fb (I32.repr n))) (by omega) job' cnt' pd' ps'
      (by obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := ad
          exact ⟨⟨x+1,by rw [hx,Int.mul_add,Int.mul_one]⟩,⟨y+1,by rw [hy,Int.mul_add,Int.mul_one]⟩⟩)
      ⟨set_same ..,at₀.le,at₀.code⟩
    refine ⟨_,r₂,m₂,(s₁.trans s₂).trans s₃,at₂,same,fun q ok a b c d => ?_⟩
    rw [k₂ q ok a b c d,set_other _ _ _ _ (by rintro rfl; cases ok)]
    exact k₁ q ok a b c d

/-! ## Addresses -/

/-- The registers of the source program and the stack pointer, except for `t`. -/
def Only (t : Ireg) (rs rs' : Regset) : Prop := ∀ q, if_preg q = true → q ≠ IR t → rs' q = rs q

theorem immediate_run (H : Here cfg te xe fb f xf) {d s : Ireg} {o : Int32} (ne : d ≠ s) (m : Mem)
    (a : At xf fb n rs (addImmediate cfg d s o ++ k)) :
    ∃ rs', Seg cfg xe (addImmediate cfg d s o).length rs m rs' m ∧
      At xf fb (n + (addImmediate cfg d s o).length) rs' k ∧
      rs' (IR d) = Val.add (rs (IR s)) (Vint o) ∧ Only d rs rs' := by
  have e : addImmediate cfg d s o = addimm cfg d s o [] := if_neg fun h => ne h.1
  rw [e] at a ⊢
  obtain ⟨r,run,v,keep⟩ := addimm_correct cfg xe.symbols (Mem.valid_pointer m) rs [] d s o
  obtain ⟨seg,b⟩ := a.straight H run
  exact ⟨r,seg,b,v,fun q ok ne => keep q ne ok⟩

private theorem add_zero_ptr {b : Block} {o : Int32} : Val.add (Vptr b o) (Vint 0) = Vptr b o :=
  congrArg (Vptr b) (BitVec.add_zero o)

/-- The result of `smallArg`. A register argument needs no code. -/
theorem small_arg (H : Here cfg te xe fb f xf) {sz : Int} {t b : Ireg} {e : Arg} {o : Int32} {g : Symbols}
    {bb : Block} {p : Int32} (h : smallArg cfg sz t e = .ok (x,b,o)) (nt : t ≠ IR13) (m : Mem)
    (ev : eval_builtin_arg cfg g rs (rs (IR IR13)) m e = some (Vptr bb p)) (a : At xf fb n rs (x ++ k)) :
    ∃ rs', Seg cfg xe x.length rs m rs' m ∧ At xf fb (n + x.length) rs' k ∧
      Val.add (rs' (IR b)) (Vint o) = Vptr bb p ∧ Only t rs rs' ∧
      ((∃ r, e = .BA (IR r) ∧ b = r ∧ rs' = rs) ∨ (∃ o, e = .BA_addrstack o) ∧ (b = IR13 ∧ rs' = rs ∨ b = t)) := by
  unfold smallArg at h
  split at h
  · next r =>
    have e : rs (IR r) = Vptr bb p := Option.some.inj ev
    cases h
    exact ⟨rs,.refl _ _,a,by rw [e]; exact add_zero_ptr,fun _ _ _ => rfl,.inl ⟨_,rfl,rfl,rfl⟩⟩
  · next ofs =>
    have sp : Val.add (rs (IR IR13)) (Vint ofs) = Vptr bb p := by
      have := Option.some.inj ev
      revert this
      cases rs (IR IR13) <;> intro h <;> first | (cases h; done) | exact h
    split at h <;> cases h
    · exact ⟨rs,.refl _ _,a,sp,fun _ _ _ => rfl,.inr ⟨⟨_,rfl⟩,.inl ⟨rfl,rfl⟩⟩⟩
    · obtain ⟨rs',s,a',v,keep⟩ := immediate_run H nt m a
      exact ⟨rs',s,a',by rw [v,sp]; exact add_zero_ptr,keep,.inr ⟨⟨_,rfl⟩,.inr rfl⟩⟩
  · cases h

theorem large_arg (H : Here cfg te xe fb f xf) {t : Ireg} {e : Arg} {g : Symbols}
    {bb : Block} {p : Int32} (h : largeArg cfg t e = .ok x) (nt : t ≠ IR13) (m : Mem)
    (ev : eval_builtin_arg cfg g rs (rs (IR IR13)) m e = some (Vptr bb p)) (a : At xf fb n rs (x ++ k)) :
    ∃ rs', Seg cfg xe x.length rs m rs' m ∧ At xf fb (n + x.length) rs' k ∧
      rs' (IR t) = Vptr bb p ∧ Only t rs rs' := by
  unfold largeArg at h
  split at h
  · next r =>
    cases h
    have e : rs (IR r) = Vptr bb p := Option.some.inj ev
    split at a
    next h => subst h; rw [if_pos rfl]; exact ⟨rs,.refl _ _,a,e,fun _ _ _ => rfl⟩
    next h =>
      rw [if_neg h]
      have e' : exec_instr cfg xe.symbols xf (Pmov t (SOreg r)) rs m =
        some ⟨nextinstr_nf (set rs (IR t) (rs (IR r))),m⟩ := rfl
      obtain ⟨s,b⟩ := a.plain H rfl e' rfl
      refine ⟨_,s,b,by simp [e],fun q ok ne => ?_⟩
      cases q <;> first | (cases ok; done) | (simp only [nf_ir,nf_fr]; exact set_other _ _ _ _ ne)
  · next ofs =>
    cases h
    obtain ⟨rs',s,a',v,keep⟩ := immediate_run H nt m a
    refine ⟨rs',s,a',?_,keep⟩
    rw [v]
    have := Option.some.inj ev
    revert this
    cases rs (IR IR13) <;> intro h <;> first | (cases h; done) | exact h
  · cases h

/-- `At.straight` for code with a given end. -/
theorem straight_to (H : Here cfg te xe fb f xf) {k₀ : Code}
    (h : Straight cfg xe.symbols (Mem.valid_pointer m) x rs k₀ rs') :
    ∃ u, x = u ++ k₀ ∧ ∀ n, At xf fb n rs (x ++ k) →
      Seg cfg xe u.length rs m rs' m ∧ At xf fb (n+u.length) rs' (k₀ ++ k) := by
  induction h with
  | @one i k₀ rs rs' step pc =>
    have pl := exec_data_plain step
    exact ⟨[i],rfl,fun n a => a.plain H pl (by simp [exec_instr,step]) pc⟩
  | @cons i x r mid _ _ step pc _ ih =>
    obtain ⟨u,rfl,run⟩ := ih
    have pl := exec_data_plain step
    refine ⟨i :: u,rfl,fun n a => ?_⟩
    obtain ⟨s,b⟩ := a.plain H (k := u ++ _ ++ k) (m := m) (m' := m) pl (by simp [exec_instr,step]) pc
    obtain ⟨s',b'⟩ := run _ b
    have len : (i :: u).length = 1 + u.length := by rw [List.length_cons]; omega
    rw [len]
    exact ⟨s.trans s',by rwa [← Nat.add_assoc]⟩

/-! ## The builtin -/

/-- The registers that a block copy does not change. -/
def Spared (q : Preg) : Prop :=
  if_preg q = true ∧ q ≠ IR IR2 ∧ q ≠ IR IR3 ∧ q ≠ IR IR12 ∧ q ≠ IR IR14 ∧ q ≠ FR .FR7

private theorem align_pow {al : Int} (h : al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8) {o : Int} (d : al ∣ o) :
    (4 ≤ al.toNat → (4:Int) ∣ o) ∧ (2 ≤ al.toNat → (2:Int) ∣ o) := by
  rcases h with rfl|rfl|rfl|rfl <;> refine ⟨fun g => ?_,fun g => ?_⟩ <;> first
    | (exact absurd g (by decide))
    | omega

private theorem width_mem {al : Int} : Inline.copyWidth al ∈ [1,2,4] := by
  unfold Inline.copyWidth; split <;> (try split) <;> simp

private theorem width_dvd {al : Int} (h : al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8) : (Inline.copyWidth al : Int) ∣ al := by
  rcases h with rfl|rfl|rfl|rfl <;> decide

private theorem arg_same {e : Arg} {g : Symbols} {v : Val} {t : Ireg}
    (sh : (∃ r, e = .BA (IR r)) ∨ ∃ o, e = .BA_addrstack o)
    (ev : eval_builtin_arg cfg g rs (rs (IR IR13)) m e = some v) (o : Only t rs rs') (ne : .BA (IR t) ≠ e)
    (nt : t ≠ IR13) : eval_builtin_arg cfg g rs' (rs' (IR IR13)) m e = some v := by
  rw [← ev]
  have sp : rs' (IR IR13) = rs (IR IR13) := o _ rfl (by simpa using nt.symm)
  rcases sh with ⟨r,rfl⟩|⟨o',rfl⟩
  · simp only [eval_builtin_arg]
    rw [o _ rfl (by rintro e; exact ne (by rw [← e]))]
  · simp only [eval_builtin_arg,sp]

private theorem small_shape {sz : Int} {t b : Ireg} {e : Arg} {o : Int32}
    (h : smallArg cfg sz t e = .ok (x,b,o)) : (∃ r, e = .BA (IR r)) ∨ ∃ o, e = .BA_addrstack o := by
  unfold smallArg at h
  split at h
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩
  · cases h

private theorem large_shape {t : Ireg} {e : Arg} (h : largeArg cfg t e = .ok x) :
    (∃ r, e = .BA (IR r)) ∨ ∃ o, e = .BA_addrstack o := by
  unfold largeArg at h
  split at h
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩
  · cases h

private theorem unlabelled {k₀ c : Code} (h : NoLabel k₀ c) : ∃ u, c = u ++ k₀ ∧ ∀ l, Plabel l ∉ u := by
  induction h with
  | refl => exact ⟨[],rfl,by simp⟩
  | @cons i _ hi _ ih =>
    obtain ⟨u,rfl,no⟩ := ih
    refine ⟨i :: u,rfl,fun l m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · cases hi
    · exact no l m

theorem memcpy_run (H : Here cfg te xe fb f xf) {sz al : Int} {dst src : Arg} {lbl : Pos} {se : Senv} {g : Symbols}
    {vs : List Val} {v : Val} {tr : Trace} (h : Inline.memcpy cfg lbl sz al dst src = .ok x)
    (ev : [dst,src].mapM (eval_builtin_arg cfg g rs (rs (IR IR13)) m) = some vs)
    (c : Events.memcpy sz al se vs m tr v m') (dd : DataArg dst) (ds : DataArg src)
    (lab : ∀ u w, x = u ++ Plabel lbl :: w → Plabel lbl ∉ u →
      label_pos lbl 0 xf.fn_code = some (n + u.length + 1))
    (a : At xf fb n rs (x ++ k)) :
    tr = [] ∧ v = Vundef ∧ ∃ j rs' m₁, Seg cfg xe j rs m rs' m₁ ∧ At xf fb (n + x.length) rs' k ∧ Alike m' m₁ ∧
      ∀ q, Spared q → rs' q = rs q := by
  obtain ⟨vd,vs',ed,es,rfl⟩ := mapM_two ev
  cases c with
  | @intro _ bd od bs os _ bytes _ hal hsz halSz hsrc hdst hsep hl hs =>
  refine ⟨rfl,rfl,?_⟩
  obtain ⟨sn,rfl⟩ : ∃ sn : Nat, sz = sn := ⟨sz.toNat,by omega⟩
  have job : Job m bd (I32.unsigned od) bs (I32.unsigned os) sn m' := ⟨⟨_,hl,hs⟩,hsep⟩
  have pd : ∀ {v}, v = Vptr bd od → Points v bd (I32.unsigned od) sn :=
    fun e => ⟨od,e,fun p => ⟨rfl,(hdst (by omega)).2⟩⟩
  have ps : ∀ {v}, v = Vptr bs os → Points v bs (I32.unsigned os) sn :=
    fun e => ⟨os,e,fun p => ⟨rfl,(hsrc (by omega)).2⟩⟩
  unfold Inline.memcpy at h
  split at h
  · cases h
  next valid =>
  simp only [not_or] at valid
  dsimp only at h
  split at h
  next small =>
    obtain ⟨⟨a₁,r₁,o₁⟩,h₁,h⟩ := Res.bind_inversion h
    obtain ⟨⟨a₂,r₂,o₂⟩,h₂,h⟩ := Res.bind_inversion h
    cases h
    have as := align_pow (al := al)
    generalize hs' : (if dst = BuiltinArg.BA (IR IR2) then IR3 else IR2) = s at h₁
    generalize hd' : (if src = BuiltinArg.BA (IR IR3) then IR2 else IR3) = d at h₂
    have s2 : s = IR2 ∧ dst ≠ .BA (IR IR2) ∨ s = IR3 ∧ dst = .BA (IR IR2) := by
      split at hs'
      · exact .inr ⟨hs'.symm,by assumption⟩
      · exact .inl ⟨hs'.symm,by assumption⟩
    have d2 : d = IR3 ∧ src ≠ .BA (IR IR3) ∨ d = IR2 ∧ src = .BA (IR IR3) := by
      split at hd'
      · exact .inr ⟨hd'.symm,by assumption⟩
      · exact .inl ⟨hd'.symm,by assumption⟩
    have s13 : s ≠ IR13 := by rcases s2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    have d13 : d ≠ IR13 := by rcases d2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    rw [List.append_assoc,List.append_assoc] at a
    obtain ⟨rs₁,q₁,at₁,v₁,k₁,sh₁⟩ := small_arg H h₁ s13 m es a
    have ed₁ := arg_same (small_shape h₂) ed k₁ (by
      rcases s2 with ⟨rfl,e⟩|⟨rfl,e⟩
      · exact e.symm
      · rw [e]; simp) s13
    obtain ⟨rs₂,q₂,at₂,v₂,k₂,sh₂⟩ := small_arg H h₂ d13 m ed₁ at₁
    have keep : rs₂ (IR r₁) = rs₁ (IR r₁) := by
      rcases sh₂ with ⟨_,_,_,e⟩|⟨⟨_,e⟩,_⟩
      · rw [e]
      · refine k₂ _ rfl fun eq => ?_
        have eq := Preg.IR.inj eq
        rcases sh₁ with ⟨r,rfl,rfl,_⟩|⟨⟨_,rfl⟩,⟨rfl,_⟩|rfl⟩
        · rcases d2 with ⟨rfl,g⟩|⟨rfl,g⟩
          · exact g (by rw [eq])
          · rw [eq] at g; simp at g
        · exact d13 eq.symm
        · rcases s2 with ⟨rfl,_⟩|⟨rfl,g⟩
          · rcases d2 with ⟨rfl,_⟩|⟨rfl,g⟩
            · cases eq
            · simp at g
          · rw [g] at e; simp at e
    have ns : r₁ ≠ IR14 := by
      rcases sh₁ with ⟨r,rfl,rfl,_⟩|⟨_,⟨rfl,_⟩|rfl⟩
      · exact not_ra ds
      · decide
      · rcases s2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    have nd : r₂ ≠ IR14 := by
      rcases sh₂ with ⟨r,rfl,rfl,_⟩|⟨_,⟨rfl,_⟩|rfl⟩
      · exact not_ra dd
      · decide
      · rcases d2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    obtain ⟨rs₃,m₁,q₃,at₃,same,k₃⟩ := small_run H ns nd (al := al.toNat) job (pd v₂) (ps (by rw [keep]; exact v₁))
      (fun p g => ⟨(as hal (hdst (by omega)).1).1 g,(as hal (hsrc (by omega)).1).1 g⟩)
      (fun p g => ⟨(as hal (hdst (by omega)).1).2 g,(as hal (hsrc (by omega)).1).2 g⟩) at₂
    refine ⟨_,rs₃,m₁,(q₁.trans q₂).trans q₃,?_,same,fun q ⟨ok,h2,h3,_,h14,h7⟩ => ?_⟩
    · rw [List.length_append,List.length_append,← Nat.add_assoc,← Nat.add_assoc]; exact at₃
    · rw [k₃ q ok h14 h7,k₂ q ok (by rcases d2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption),
        k₁ q ok (by rcases s2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption)]
  next large =>
    obtain ⟨a₁,h₁,h⟩ := Res.bind_inversion h
    obtain ⟨a₂,h₂,h⟩ := Res.bind_inversion h
    cases h
    generalize hs' : (if dst = BuiltinArg.BA (IR IR2) then IR3 else IR2) = s at h₁ h₂ a lab
    generalize hd' : (if s = IR2 then IR3 else IR2) = d at h₂ a lab
    have s2 : s = IR2 ∧ dst ≠ .BA (IR IR2) ∨ s = IR3 ∧ dst = .BA (IR IR2) := by
      split at hs'
      · exact .inr ⟨hs'.symm,by assumption⟩
      · exact .inl ⟨hs'.symm,by assumption⟩
    have sd : s = IR2 ∧ d = IR3 ∨ s = IR3 ∧ d = IR2 := by
      rcases s2 with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact .inl ⟨rfl,hd'.symm⟩
      · exact .inr ⟨rfl,hd'.symm⟩
    have s13 : s ≠ IR13 := by rcases sd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have d13 : d ≠ IR13 := by rcases sd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have ne : s ≠ d ∧ s ≠ IR12 ∧ s ≠ IR14 ∧ d ≠ IR12 ∧ d ≠ IR14 := by
      rcases sd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    generalize hw : Inline.copyWidth al = w at *
    have w3 : w ∈ [1,2,4] := hw ▸ width_mem
    have wa : (w:Int) ∣ al := hw ▸ width_dvd hal
    have wp : 0 < w := by simp only [List.mem_cons,List.not_mem_nil,or_false] at w3; omega
    have wsn : (w:Int) ∣ sn := Int.dvd_trans wa halSz
    have wn : w ∣ sn := Int.natCast_dvd_natCast.mp wsn
    obtain ⟨c,hc⟩ : ∃ c, sn = (c+1)*w := by
      obtain ⟨q,hq⟩ := wn
      cases q with
      | zero => rw [Nat.mul_zero] at hq; omega
      | succ q => exact ⟨q,by rw [hq,Nat.mul_comm]⟩
    have quot : (sn:Int) / w = ((c+1 : Nat):Int) := by
      rw [← Int.natCast_ediv,hc,Nat.mul_div_cancel _ wp]
    have small : ((c+1 : Nat):Int) ≤ I32.max_unsigned := by
      have : c+1 ≤ sn := by rw [hc]; exact Nat.le_mul_of_pos_right _ wp
      omega
    rw [List.append_assoc,List.append_assoc] at a
    obtain ⟨rs₁,q₁,at₁,v₁,k₁⟩ := large_arg H h₁ s13 m es a
    have ed₁ := arg_same (large_shape h₂) ed k₁ (by
      rcases s2 with ⟨rfl,e⟩|⟨rfl,e⟩
      · exact e.symm
      · rw [e]; simp) s13
    obtain ⟨rs₂,q₂,at₂,v₂,k₂⟩ := large_arg H h₂ d13 m ed₁ at₁
    have v₁' : rs₂ (IR s) = Vptr bs os := by rw [k₂ _ rfl (by simpa using ne.1)]; exact v₁
    unfold Inline.largeCopy at at₂ lab ⊢
    rw [hw,quot] at at₂ lab ⊢
    obtain ⟨rs₃,st,cnt,k₃⟩ := loadimm_correct cfg xe.symbols (Mem.valid_pointer m) rs₂
      [Plabel lbl,Pcopy_p w s d,Pbne lbl] IR14 (I32.repr ((c+1 : Nat):Int))
    obtain ⟨u,hu,run⟩ := straight_to (k := k) H st
    obtain ⟨u',hu',no⟩ := unlabelled (nolabel_loadimm (cfg := cfg) (d := IR14)
      (n := I32.repr ((c+1 : Nat):Int)) (k := [Plabel lbl,Pcopy_p w s d,Pbne lbl]))
    obtain rfl := List.append_cancel_right (hu.symm.trans hu')
    rw [hu] at lab ⊢
    obtain ⟨q₃,at₃⟩ := run _ at₂
    have e' : exec_instr cfg xe.symbols xf (Plabel lbl) rs₃ m = some ⟨nextinstr rs₃,m⟩ := rfl
    obtain ⟨q₄,at₄⟩ := at₃.plain H rfl e' rfl
    have lab := lab (a₁ ++ a₂ ++ u) [Pcopy_p w s d,Pbne lbl] (by simp) (by
      simp [large_arg_nolabel h₁,large_arg_nolabel h₂,no])
    have pos : n + a₁.length + a₂.length + u.length + 1 = n + (a₁ ++ a₂ ++ u).length + 1 := by simp; omega
    rw [pos] at at₄
    have vs₄ : nextinstr rs₃ (IR s) = Vptr bs os := by
      rw [next_ir,k₃ _ (by simpa using ne.2.2.1) rfl]; exact v₁'
    have vd₄ : nextinstr rs₃ (IR d) = Vptr bd od := by
      rw [next_ir,k₃ _ (by simpa using ne.2.2.2.2) rfl]; exact v₂
    subst hc
    obtain ⟨j,rs₄,m₁,q₅,at₅,same,k₅⟩ := loop_run H ne w3 lab c small job (rs := nextinstr rs₃) cnt (pd vd₄) (ps vs₄)
      ⟨Int.dvd_trans wa (hdst (by omega)).1,Int.dvd_trans wa (hsrc (by omega)).1⟩ at₄
    refine ⟨_,rs₄,m₁,(((q₁.trans q₂).trans q₃).trans q₄).trans q₅,?_,same,fun q ⟨ok,h2,h3,h12,h14,h7⟩ => ?_⟩
    · have : n + (a₁ ++ a₂ ++ (u ++ [Plabel lbl,Pcopy_p w s d,Pbne lbl])).length = n + (a₁ ++ a₂ ++ u).length + 1 + 2 := by
        simp; omega
      rw [this]; exact at₅
    · have ns : q ≠ IR s := by rcases sd with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
      have nd : q ≠ IR d := by rcases sd with ⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption
      rw [k₅ q ok h14 h12 ns nd]
      have : nextinstr rs₃ q = rs₃ q := by cases q <;> first | (cases ok; done) | rfl
      rw [this,k₃ q h14 ok,k₂ q ok nd,k₁ q ok ns]

end LCC.ARM.Expanded
