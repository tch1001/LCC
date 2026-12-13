/- A complete, relocated two-function example family. The caller invokes
   a constant-return leaf, adds one by a 32-bit LEA and returns. -/
import LCC.X86.Binary.Call

namespace LCC.Binary
open Machine

def enterCode : Asm.code :=
  [.Psubq_ri .RSP 8, .Pcfi_adjust 8, .Pleaq .RAX (.Addrmode (some .RSP) none (.inl 16)),
   .Pmovq_mr (.Addrmode (some .RSP) none (.inl 0)) .RAX]

def finishCode : Asm.code :=
  [.Pleal .RAX (.Addrmode (some .RAX) none (.inl 1)), .Paddq_ri .RSP 8, .Pret]

def callerCode (id : Ident) (sg : Signature) : Asm.code :=
  enterCode ++ .Pcall_s id sg :: finishCode

def enterBytes : Bytes :=
  [0x48,0x83,0xec,8] ++ [0x48,0x8d,0x44,0x24,16] ++ [0x48,0x89,0x04,0x24]

def finishBytes : Bytes := [0x67,0x8d,0x40,1] ++ [0x48,0x83,0xc4,8] ++ [0xc3]

theorem enterExact : Exact enterCode enterBytes := by
  refine .cons (xs := [0x48,0x83,0xec,8]) ?_
    (.cons (xs := []) ?_
    (.cons (xs := [0x48,0x8d,0x44,0x24,16]) ?_
    (.cons (xs := [0x48,0x89,0x04,0x24]) ?_ .nil)))
  all_goals
    intro _ _ _ _ _ h
    cases h with
    | plain hp => cases hp <;> first | rfl | (rename_i hm; cases hm; rfl)
    | branch form | global form | rip form => cases form

theorem finishExact : Exact finishCode finishBytes := by
  refine .cons (xs := [0x67,0x8d,0x40,1]) ?_
    (.cons (xs := [0x48,0x83,0xc4,8]) ?_ (.cons (xs := [0xc3]) ?_ .nil))
  all_goals
    intro _ _ _ _ _ h
    cases h with
    | plain hp => cases hp <;> first | rfl | (rename_i hm; cases hm; rfl)
    | branch form | global form | rip form => cases form

theorem Body.caller_form {u s id sg} (h : Body u s (callerCode id sg)) :
    ∃ t d, CallSite u s t enterCode id sg 13 d ∧
      s.exe.bytes u.exe = enterBytes ++ (0xe8 :: d) ++ finishBytes := by
  unfold callerCode at h
  obtain ⟨ms,rs,hn,hr,hs⟩ := h
  obtain ⟨pre,f,post,hp,hf,ho,he,hrels,ht⟩ := hs.cut
  have ⟨op,ep,_⟩ := enterExact.bytes hp
  have ⟨ot,et,_⟩ := finishExact.bytes ht
  have len : pre.obj.length = 13 := by rw [op]; rfl
  obtain ⟨ob,obytes⟩ := slice_middle ho
  obtain ⟨eb,ebytes⟩ := slice_middle he
  rw [← hp.length_eq] at eb ebytes
  rw [Nat.zero_add,len] at hf
  rw [len] at ob obytes eb ebytes
  have site : Site u s enterCode (.Pcall_s id sg) 13 f := by
    refine ⟨⟨ms,pre,hp,len,hf⟩,ob,eb,obytes,ebytes,?_⟩
    intro r hmem
    apply ((hr.2.2.2 r).mp ?_).1
    change rs = _ at hrels
    rw [hrels]
    exact List.mem_append_left _ (List.mem_append_right _ hmem)
  rw [ep,et] at he
  cases hf with
  | plain hp => cases hp
  | branch form | rip form => cases form
  | global form target tab width reach =>
    cases form
    exact ⟨_,_,⟨site,target,tab,width,reach⟩,he⟩

namespace Machine

theorem Loaded.store_disjoint {exe s bias m a x}
    (h : Loaded exe s bias m) (sep : Apart a 8 (bias+s.addr) s.size) :
    Loaded exe s bias (store m a x) := by
  intro i hi
  have no : ¬(a ≤ bias+s.addr+i ∧ bias+s.addr+i < a+8) := by unfold Apart at sep; omega
  simpa only [store, if_neg no] using h i hi

theorem run_enter {m p sp} (h : Holds m p enterBytes)
    (lo : 8 ≤ sp) (hi : sp+8 < 2^64) (a : Nat) :
    run 3 ⟨p,sp,a,m⟩ = some ⟨p+13,sp-8,sp+8,store m (sp-8) (sp+8)⟩ := by
  obtain ⟨first,sto⟩ := h.split
  obtain ⟨sub,lea⟩ := first.split
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] at lea sto
  have hl := lea_rax (sp := sp-8) (a := a) lea (by omega)
  rw [show sp-8+16 = sp+8 by omega] at hl
  rw [run, sub_rsp sub lo (by omega), Option.bind_some, run, hl, Option.bind_some,
    run, store_rax sto, Option.bind_some]
  rfl

theorem run_finish {m p sp ra} (n : LCC.Int32) (h : Holds m p finishBytes)
    (stk : Holds m (sp+8) (digits 8 ra)) (hi : sp+16 < 2^64) (addr : ra < 2^64) :
    run 3 ⟨p,sp,n.toNat,m⟩ = some ⟨ra,sp+16,(I32.add n 1).toNat,m⟩ := by
  obtain ⟨initial,re⟩ := h.split
  obtain ⟨lea,add⟩ := initial.split
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] at re add
  have hl : step ⟨p,sp,n.toNat,m⟩ = some ⟨p+4,sp,(I32.add n 1).toNat,m⟩ := by
    simp only [Holds, List.length_cons, List.length_nil, fetch_succ, List.cons.injEq,
      Nat.add_assoc, Nat.reduceAdd] at lea
    rw [I32.add_unsigned]
    simp only [step, lea.1, lea.2.1, lea.2.2.1, lea.2.2.2.1, and_self, if_true]
    rfl
  rw [run, hl, Option.bind_some, run, add_rsp add (by omega), Option.bind_some,
    run, ret re stk hi addr, Option.bind_some]
  rfl

/-- Stack space for the caller's scratch word, pushed return address and
    callee scratch word, with both code ranges disjoint from the stack. -/
structure CallerEntry (exe : ByteArray) (s t : Elf.Symbol) (bias sp ra : Nat) (m : Mem) : Prop where
  main : Entry exe s bias sp ra m
  callee : Loaded exe t bias m
  target : bias+t.addr+t.size ≤ 2^64
  stack : 24 ≤ sp
  callerApart : Apart (sp-24) 32 (bias+s.addr) s.size
  calleeApart : Apart (sp-24) 32 (bias+t.addr) t.size

def afterCall (m : Mem) (sp resume : Nat) : Mem :=
  store (store (store m (sp-8) (sp+8)) (sp-16) resume) (sp-24) (sp-8)

end Machine

/-- Execute all thirteen instructions, including the relocated CALL and both
    returns. Address and memory hypotheses are independent of the result. -/
theorem run_caller {u s t id sg d bias sp ra m n}
    (site : CallSite u s t enterCode id sg 13 d)
    (bytes : s.exe.bytes u.exe = enterBytes ++ (0xe8 :: d) ++ finishBytes)
    (callee : Body u t (constantMain n))
    (entry : CallerEntry u.exe s.exe t.exe bias sp ra m) (a : Nat) :
    run 13 ⟨bias+s.exe.addr,sp,a,m⟩ =
      some ⟨ra,sp+8,(I32.add n 1).toNat,afterCall m sp (bias+s.exe.addr+18)⟩ := by
  let pc := bias+s.exe.addr
  let mem1 := store m (sp-8) (sp+8)
  let mem2 := afterCall m sp (pc+18)
  have sz : s.exe.size = 27 := by
    have := congrArg List.length bytes
    simp only [Elf.Symbol.bytes,slice_length,List.length_append,List.length_cons,site.width] at this
    exact this
  have tz : t.exe.size = 23 := by
    have := congrArg List.length callee.constant_bytes.2.1
    simpa only [Elf.Symbol.bytes,slice_length,leafBytes_length] using this
  have lo := entry.stack
  have hi := entry.main.stackRange
  have sc := entry.callerApart
  have st := entry.calleeApart
  have rc := entry.main.codeRange
  have rt := entry.target
  unfold Apart at sc st
  have caller : Loaded u.exe s.exe bias m := entry.main.loaded
  have start := caller.holds
  rw [bytes] at start
  have first := run_enter start.split.1.split.1 (by omega) hi a
  have caller' : Loaded u.exe s.exe bias mem1 :=
    caller.store_disjoint (by unfold Apart; omega)
  have callee' : Loaded u.exe t.exe bias mem1 :=
    entry.callee.store_disjoint (by unfold Apart; omega)
  have call := site.roundtrip (a := sp+8) (sp := sp-8) callee caller' callee'
    (by omega) (by omega) (by omega) (by omega) (by unfold Apart; omega)
  dsimp only at call
  rw [show sp-8-8 = sp-16 by omega, show sp-8-16 = sp-24 by omega] at call
  have last : Loaded u.exe s.exe bias mem2 :=
    (caller'.store_disjoint (a := sp-16) (by unfold Apart; omega)).store_disjoint
      (a := sp-24) (by unfold Apart; omega)
  have stk : Holds mem2 sp (digits 8 ra) :=
    ((entry.main.returnSlot.disjoint (a := sp-8) (.inl (by omega))).disjoint
      (a := sp-16) (.inl (by omega))).disjoint (a := sp-24) (.inl (by omega))
  have code := last.holds
  rw [bytes] at code
  have tail := code.split.2
  have len : (enterBytes ++ 0xe8 :: d).length = 18 := by
    rw [List.length_append, List.length_cons, site.width]; rfl
  rw [len] at tail
  have endRun := run_finish (sp := sp-8) n tail (by rwa [show sp-8+8 = sp by omega])
    (by omega) entry.main.address
  rw [show sp-8+16 = sp+8 by omega] at endRun
  rw [run_add 3 10, first, Option.bind_some, run_add 7 3]
  change (run 7 ⟨pc+13,sp-8,sp+8,mem1⟩).bind (run 3) = _
  rw [call, Option.bind_some]
  exact endRun

/-- End-to-end byte execution for a checked calling pair. The two membership
    assumptions identify program functions only, not their file positions,
    byte encodings, call destination, or relocation rows. -/
theorem validated_caller {name p obj exe id sg n} {main leaf : Asm.Function}
    (ok : validate name p obj exe = true)
    (hm : (p.prog_main, Globdef.Gfun (.Internal main)) ∈ p.prog_defs)
    (hc : main.fn_code = callerCode id sg)
    (hl : (id, Globdef.Gfun (.Internal leaf)) ∈ p.prog_defs)
    (hv : leaf.fn_code = constantMain n) :
    ∃ s t d, Located ⟨name,p,obj,exe⟩ p.prog_main s ∧
      CallSite ⟨name,p,obj,exe⟩ s t enterCode id sg 13 d ∧
      ∀ bias sp ra m a, CallerEntry exe s.exe t.exe bias sp ra m →
        run 13 ⟨bias+s.exe.addr,sp,a,m⟩ =
          some ⟨ra,sp+8,(I32.add n 1).toNat,afterCall m sp (bias+s.exe.addr+18)⟩ := by
  have valid := validate_sound ok
  obtain ⟨s,hs,hb⟩ := valid.definition hm
  obtain ⟨t,ht,he⟩ := valid.definition hl
  rw [hc] at hb
  rw [hv] at he
  obtain ⟨t',d,site,bytes⟩ := hb.caller_form
  have te := site.target.unique ht
  subst t'
  exact ⟨s,t,d,hs,site,fun _ _ _ _ a h => run_caller site bytes he h a⟩

end LCC.Binary
