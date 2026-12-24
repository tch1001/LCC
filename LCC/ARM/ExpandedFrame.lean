/- Frame setup and release in expanded code, on byte memory. The word model
   of ExpandFrameProof covers the same instructions without permissions. -/
import LCC.ARM.ExpandedReplay
import LCC.ARM.ExpandFrameProof

namespace LCC.ARM.Expanded
open Asm Asmexpand Preg Ireg Asmgen Instruction ShiftOp

variable [Offsets] [Caller] {cfg : Config} {te xe : Genv Asm.Fundef} {fb : Block} {f xf : Function} {rs rs' r s : Regset}
  {m m' m₂ : Mem} {c k x : Code} {i : Instruction} {n j : Nat}

/-- A position in the expanded function and the code that follows. -/
structure At (xf : Function) (fb : Block) (n : Nat) (rs : Regset) (c : Code) : Prop where
  pc : rs PC = Vptr fb (I32.repr n)
  le : n ≤ xf.fn_code.length
  code : xf.fn_code.drop n = c

/-- Silent steps whose effect does not depend on the upper halves. -/
def Seg (cfg : Config) (xe : Genv Asm.Fundef) (n : Nat) (rs : Regset) (m : Mem) (rs' : Regset) (m' : Mem) :
    Prop := ∀ odd, ∃ odd', Runs cfg xe n ⟨⟨rs,odd⟩,m⟩ ⟨⟨rs',odd'⟩,m'⟩

theorem Seg.refl (rs : Regset) (m : Mem) : Seg cfg xe 0 rs m rs m := fun odd => ⟨odd,.refl _⟩

theorem Seg.trans (h : Seg cfg xe n r m s m') (g : Seg cfg xe j s m' rs' m₂) :
    Seg cfg xe (n+j) r m rs' m₂ := by
  intro odd
  obtain ⟨odd',h⟩ := h odd
  obtain ⟨odd₂,g⟩ := g odd'
  exact ⟨odd₂,h.trans g⟩

theorem At.next (a : At xf fb n rs (i :: k)) (pc : rs' PC = Val.offset_ptr (rs PC) 1) :
    At xf fb (n+1) rs' k := by
  have lt : n < xf.fn_code.length := by
    have := congrArg List.length a.code
    simp at this; omega
  exact ⟨by rw [pc,a.pc,next_place],lt,by rw [← List.drop_drop,a.code]; rfl⟩

theorem At.step (H : Here cfg te xe fb f xf) (a : At xf fb n rs (i :: k)) (hi : stays i = true)
    (e : ∀ odd, ∃ odd', exec cfg xe.symbols xf i ⟨⟨rs,odd⟩,m⟩ = some ⟨⟨rs',odd'⟩,m'⟩) :
    Seg cfg xe 1 rs m rs' m' := by
  intro odd
  obtain ⟨odd',e⟩ := e odd
  exact ⟨odd',.one (advance_of (r := ⟨rs,odd⟩) (at_code H a.pc a.le a.code) hi e)⟩

theorem At.plain (H : Here cfg te xe fb f xf) (a : At xf fb n rs (i :: k)) (hp : Asm.plain i = true)
    (e : exec_instr cfg xe.symbols xf i rs m = some ⟨rs',m'⟩)
    (pc : rs' PC = Val.offset_ptr (rs PC) 1) :
    Seg cfg xe 1 rs m rs' m' ∧ At xf fb (n+1) rs' k :=
  ⟨a.step H (plain_stays hp) fun odd => exec_plain (r := ⟨rs,odd⟩) hp e,a.next pc⟩

theorem At.straight (H : Here cfg te xe fb f xf) (a : At xf fb n rs (x ++ k))
    (h : Straight cfg xe.symbols (Mem.valid_pointer m) x rs [] rs') :
    Seg cfg xe x.length rs m rs' m ∧ At xf fb (n+x.length) rs' k := by
  generalize e : ([] : Code) = l at h
  induction h generalizing n with
  | one step pc =>
    subst e
    exact a.plain H (exec_data_plain step) (by simp [exec_instr,step]) pc
  | @cons i x r mid _ _ step pc _ ih =>
    obtain ⟨s,b⟩ := a.plain H (k := x ++ k) (m := m) (m' := m) (exec_data_plain step) (by simp [exec_instr,step]) pc
    obtain ⟨s',b'⟩ := ih b e
    have len : (i :: x).length = 1 + x.length := by rw [List.length_cons]; omega
    rw [len]
    exact ⟨s.trans s',by rwa [← Nat.add_assoc]⟩

/-- Adjusting the stack pointer. -/
theorem At.bump (H : Here cfg te xe fb f xf) {b : Block} {p inc : Int32}
    (a : At xf fb n rs (addImmediate cfg IR13 IR13 inc ++ k)) (m : Mem) (hp : rs (IR IR13) = Vptr b p) :
    ∃ rs', Seg cfg xe (addImmediate cfg IR13 IR13 inc).length rs m rs' m ∧
      At xf fb (n + (addImmediate cfg IR13 IR13 inc).length) rs' k ∧
      rs' (IR IR13) = Vptr b (p+inc) ∧ Keeps rs rs' := by
  revert a
  unfold addImmediate
  split
  · next h =>
    intro a
    rw [h.2,show p+0=p from BitVec.add_zero p]
    exact ⟨rs,.refl _ _,a,hp,fun _ _ _ => rfl⟩
  · intro a
    obtain ⟨s,run,sp,keep⟩ :=
      addimm_correct cfg xe.symbols (Mem.valid_pointer m) rs [] IR13 IR13 inc
    rw [hp] at sp
    obtain ⟨seg,b⟩ := a.straight H run
    exact ⟨s,seg,b,sp,keep⟩

private theorem keeps_sp (r : Regset) (v : Val) : Keeps r (nextinstr (set r (IR IR13) v)) := by
  intro q ne ok
  cases q <;> first | contradiction | exact set_other r (IR IR13) v _ ne

theorem exec_only {i : Instruction} {r : Regs} {t : Asm.State} (a : r.move i = none)
    (b : frames i = false) (c : jumps i = false) (e : exec_expanded cfg xf i r.rs m = some t) :
    exec cfg xe.symbols xf i ⟨r,m⟩ = some ⟨.of t.rs,t.m⟩ := by
  simp only [exec,a,b,c,e,Bool.false_eq_true,↓reduceIte]
  rfl

theorem At.cfi (H : Here cfg te xe fb f xf) {z : Int32} (a : At xf fb n rs (Pcfi_adjust z :: k)) :
    Seg cfg xe 1 rs m (nextinstr rs) m ∧ At xf fb (n+1) (nextinstr rs) k :=
  ⟨a.step H rfl fun odd => ⟨odd,rfl⟩,a.next (set_same ..)⟩

theorem At.push (H : Here cfg te xe fb f xf) {b : Block} {p : Int32} {src : Ireg}
    (a : At xf fb n rs (Ppush [src] :: k)) (hp : rs (IR IR13) = Vptr b p)
    (st : Memory.storev cfg .Mint32 m (Vptr b (p-4)) (rs (IR src)) = some m') :
    ∃ rs', Seg cfg xe 1 rs m rs' m' ∧ At xf fb (n+1) rs' k ∧ rs' (IR IR13) = Vptr b (p-4) ∧
      Keeps rs rs' := by
  have ad : Val.offset_ptr (rs (IR IR13)) (I32.repr (-4 * (([src] : List Ireg).length : Int))) =
      Vptr b (p-4) := by
    rw [hp]
    change Vptr b (p + I32.repr (-4)) = _
    rw [show I32.repr (-4) = -4 by decide,BitVec.sub_eq_add_neg]
  have e : exec_expanded cfg xf (Ppush [src]) rs m =
      some ⟨nextinstr (set rs (IR IR13) (Vptr b (p-4))),m'⟩ := by
    have w : Expanded.push cfg rs [src] (Vptr b (p-4)) m = some m' := by
      rw [Expanded.push,st]; rfl
    unfold exec_expanded
    dsimp only
    rw [ad,w]
    rfl
  refine ⟨nextinstr (set rs (IR IR13) (Vptr b (p-4))),?_,?_,rfl,keeps_sp _ _⟩
  · refine a.step H rfl fun odd => ⟨fun _ => Vundef,?_⟩
    have := exec_only (cfg := cfg) (xe := xe) (r := ⟨rs,odd⟩) rfl rfl rfl e
    exact this
  · exact a.next (by simp [nextinstr])

theorem At.store_sp (H : Here cfg te xe fb f xf) {b : Block} {p o : Int32} {src : Ireg}
    (a : At xf fb n rs (Pstr src IR13 (SOimm o) :: k)) (hp : rs (IR IR13) = Vptr b p)
    (st : Memory.storev cfg .Mint32 m (Vptr b (p+o)) (rs (IR src)) = some m') :
    Seg cfg xe 1 rs m (nextinstr rs) m' ∧ At xf fb (n+1) (nextinstr rs) k := by
  refine a.plain H rfl ?_ (set_same ..)
  change exec_store cfg .Mint32 (Val.add (rs (IR IR13)) (Vint o)) (IR src) rs m = _
  rw [hp]
  change exec_store cfg .Mint32 (Vptr b (p+o)) (IR src) rs m = _
  simp only [exec_store,st]
  rfl

theorem At.load_sp (H : Here cfg te xe fb f xf) {b : Block} {p o : Int32} {v : Val}
    (a : At xf fb n rs (Pldr IR13 IR13 (SOimm o) :: k)) (hp : rs (IR IR13) = Vptr b p)
    (ld : Memory.loadv cfg .Mint32 m (Vptr b (p+o)) = some v) :
    ∃ rs', Seg cfg xe 1 rs m rs' m ∧ At xf fb (n+1) rs' k ∧ rs' (IR IR13) = v ∧ Keeps rs rs' := by
  have e : exec_instr cfg xe.symbols xf (Pldr IR13 IR13 (SOimm o)) rs m =
      some ⟨nextinstr (set rs (IR IR13) v),m⟩ := by
    change exec_load cfg .Mint32 (Val.add (rs (IR IR13)) (Vint o)) (IR IR13) rs m = _
    rw [hp]
    change exec_load cfg .Mint32 (Vptr b (p+o)) (IR IR13) rs m = _
    simp only [exec_load,ld]
    rfl
  obtain ⟨seg,b⟩ := a.plain H rfl e (by simp [nextinstr])
  exact ⟨_,seg,b,rfl,keeps_sp _ _⟩

private theorem push_addr (q sz ofs : Int32) :
    q + -(sz - (ofs+4)) - 4 = q - sz + ofs := by
  rw [BitVec.neg_sub, ← BitVec.add_assoc, ← BitVec.add_assoc,
    BitVec.add_sub_cancel, BitVec.sub_eq_add_neg]

/-- Entry of a function with a fixed number of arguments. -/
theorem At.allocate (H : Here cfg te xe fb f xf) {sg : Signature} {sz : Int} {ofs : Ptrofs} {b : Block}
    {p : Int32} (h : Asmexpand.allocate cfg sg sz ofs = .ok x) (fixed : sg.sig_cc.cc_vararg = none)
    (a : At xf fb n rs (x ++ k)) (hp : rs (IR IR13) = Vptr b p)
    (st : Memory.storev cfg .Mint32 m (Vptr b (p - I32.repr sz + ofs)) (Vptr b p) = some m') :
    ∃ rs', Seg cfg xe x.length rs m rs' m' ∧ 0 < x.length ∧ At xf fb (n + x.length) rs' k ∧
      rs' (IR IR13) = Vptr b (p - I32.repr sz) ∧ rs' (IR IR12) = Vptr b p ∧
      ∀ q, q ≠ IR IR12 → q ≠ IR IR13 → if_preg q = true → rs' q = rs q := by
  unfold Asmexpand.allocate at h
  split at h <;> try contradiction
  simp only [fixed,Option.isSome_none,Bool.false_eq_true,↓reduceIte,List.nil_append] at h
  have mov : exec_instr cfg xe.symbols xf (Pmov IR12 (SOreg IR13)) rs m =
      some ⟨nextinstr_nf (set rs (IR IR12) (Vptr b p)),m⟩ := by
    rw [← hp]; rfl
  split at h
  · cases h
    simp only [List.cons_append,List.append_assoc] at a
    obtain ⟨s₁,a₁⟩ := a.plain H rfl mov rfl
    obtain ⟨r₂,s₂,a₂,sp₂,k₂⟩ := a₁.bump H m hp
    have hold : r₂ (IR IR12) = Vptr b p := k₂ _ (by decide) rfl
    obtain ⟨r₃,s₃,a₃,sp₃,k₃⟩ := a₂.push H sp₂ (m' := m') (by
      rw [hold,push_addr]; exact st)
    obtain ⟨r₄,s₄,a₄,sp₄,k₄⟩ := a₃.bump H m' sp₃
    obtain ⟨s₅,a₅⟩ := a₄.cfi H (m := m')
    rw [push_addr,← BitVec.sub_eq_add_neg,BitVec.add_sub_cancel] at sp₄
    have all := (k₂.trans k₃).trans k₄
    refine ⟨nextinstr r₄,?_,by simp,?_,sp₄,(k₄ _ (by decide) rfl).trans ((k₃ _ (by decide) rfl).trans hold),?_⟩
    · have := (((s₁.trans s₂).trans s₃).trans s₄).trans s₅
      refine Eq.mp ?_ this
      congr 1
      simp only [List.length_cons,List.length_append,List.length_nil]; omega
    · refine Eq.mp ?_ a₅
      congr 1
      simp only [List.length_cons,List.length_append,List.length_nil]; omega
    · intro q ne ne' ok
      have e := (all q ne' ok).trans (show nextinstr_nf (set rs (IR IR12) (Vptr b p)) q = rs q by
        cases q <;> first | contradiction | exact set_other rs (IR IR12) (Vptr b p) _ ne)
      cases q <;> first | contradiction | exact e
  · cases h
    simp only [List.cons_append,List.append_assoc] at a
    obtain ⟨s₁,a₁⟩ := a.plain H rfl mov rfl
    obtain ⟨r₂,s₂,a₂,sp₂,k₂⟩ := a₁.bump H m hp
    have hold : r₂ (IR IR12) = Vptr b p := k₂ _ (by decide) rfl
    obtain ⟨s₃,a₃⟩ := a₂.cfi H (m := m)
    rw [← BitVec.sub_eq_add_neg] at sp₂
    obtain ⟨s₄,a₄⟩ := a₃.store_sp H (m' := m') sp₂ (by
      rw [show nextinstr r₂ (IR IR12) = Vptr b p from hold]; exact st)
    refine ⟨nextinstr (nextinstr r₂),?_,by simp,?_,sp₂,hold,?_⟩
    · have := ((s₁.trans s₂).trans s₃).trans s₄
      refine Eq.mp ?_ this
      congr 1
      simp only [List.length_cons,List.length_append,List.length_nil]; omega
    · refine Eq.mp ?_ a₄
      congr 1
      simp only [List.length_cons,List.length_append,List.length_nil]; omega
    · intro q ne ne' ok
      have e := (k₂ q ne' ok).trans (show nextinstr_nf (set rs (IR IR12) (Vptr b p)) q = rs q by
        cases q <;> first | contradiction | exact set_other rs (IR IR12) (Vptr b p) _ ne)
      cases q <;> first | contradiction | exact e

/-- Exit. The saved link is needed when the frame is large. -/
theorem At.release (H : Here cfg te xe fb f xf) {sg : Signature} {sz : Int} {ofs : Ptrofs} {b : Block}
    {p : Int32} (h : Asmexpand.release cfg sg sz ofs = .ok x) (fixed : sg.sig_cc.cc_vararg = none)
    (a : At xf fb n rs (x ++ k)) (hp : rs (IR IR13) = Vptr b (p - I32.repr sz))
    (ld : Memory.loadv cfg .Mint32 m (Vptr b (p - I32.repr sz + ofs)) = some (Vptr b p)) :
    ∃ rs', Seg cfg xe x.length rs m rs' m ∧ At xf fb (n + x.length) rs' k ∧
      rs' (IR IR13) = Vptr b p ∧ Keeps rs rs' := by
  unfold Asmexpand.release at h
  split at h <;> try contradiction
  simp only [frameExtra,fixed,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Int.add_zero] at h
  split at h
  · cases h
    obtain ⟨r₂,s₂,a₂,sp₂,k₂⟩ := a.bump H m hp
    rw [BitVec.sub_add_cancel] at sp₂
    exact ⟨r₂,s₂,a₂,sp₂,k₂⟩
  split at h
  · cases h
    rw [List.append_assoc] at a
    obtain ⟨r₂,s₂,a₂,sp₂,k₂⟩ := a.bump H m hp
    obtain ⟨r₃,s₃,a₃,sp₃,k₃⟩ := a₂.load_sp H (m := m) sp₂ (by
      rw [show p - I32.repr sz + ofs + 0 = p - I32.repr sz + ofs from BitVec.add_zero _]; exact ld)
    refine ⟨r₃,?_,?_,sp₃,k₂.trans k₃⟩
    · rw [List.length_append]; exact s₂.trans s₃
    · rw [List.length_append,← Nat.add_assoc]; exact a₃
  · cases h
    obtain ⟨r₂,s₂,a₂,sp₂,k₂⟩ := a.load_sp H (m := m) hp ld
    exact ⟨r₂,s₂,a₂,sp₂,k₂⟩

end LCC.ARM.Expanded
