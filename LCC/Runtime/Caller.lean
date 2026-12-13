/-
  Direct calls to variadic functions. Execute the caller's vector count
  fixup and symbol transfer, then materialize the saved PC on stack.
-/
import LCC.Runtime.FrameFetch

namespace LCC.Runtime.X86.Vararg

open Asm Asmexpand Asmexpandaux

def callerCode (id : Ident) (sg : Signature) (count : Int) : List Instruction :=
  [.Pmovl_ri .RAX (I32.repr count), .Pcall_s id sg]

private theorem bind_ok {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

theorem expand_caller [InternStringOracle] (s : Emitter) (id : Ident) (sg : Signature)
    (hv : sg.sig_cc.cc_vararg.isSome = true) (fixed rest : List Typ)
    (ha : proj_sig_args sg = fixed ++ rest) :
    (expand_instruction (.Pcall_s id sg)).run s = .ok ((),{s with current_code :=
      (callerCode id sg ((start.consume fixed).consume rest).fp).reverse ++ s.current_code}) := by
  have h := fixup s sg hv
  rw [ha, Position.consume, List.foldl_append] at h
  simp [expand_instruction,fixup_funcall,Archi.ptr64,Archi.win64,h,bind_ok]
  rfl

/-- The caller reserves one contiguous interval down through both CALL
    slots. The area above it contains any spilled arguments. -/
structure CallerStack (sp : Address) (sz : Int) (m : Mem) : Prop where
  fit : (slotBelow sp).fits (fullSize sz + 8)
  aligned : sp.off % 16 = 0
  writable : Mem.range_perm m sp.b (sp.off - 8) (sp.off + fullSize sz) .Cur .Writable

def outerSlot (sp : Address) (sz : Int) : Address := ⟨sp.b,sp.off + (fullSize sz - 8)⟩

private theorem outer_push {sp : Address} {sz : Int} {m : Mem}
    (hd : DirectFrame sz) (hs : CallerStack sp sz m) (b : Block) (pc : Ptrofs) :
    ∃ m₁, Mem.storev .Mint64 m (sp.ptr (fullSize sz - 8)) (.Vptr b pc) = some m₁ ∧
      Mem.loadv .Mint64 m₁ (sp.ptr (fullSize sz - 8)) = some (.Vptr b pc) ∧
      StackReady sp sz m₁ ∧ Mem.unchanged_on ((outerSlot sp sz).outside 8) m m₁ := by
  have hlo := (save_bounds hd).1
  have hf := hs.fit
  have ha := hs.aligned
  have hal := (save_bounds hd).2.2.1
  simp only [Address.fits,slotBelow] at hf
  have hn : 0 ≤ fullSize sz - 8 := by unfold fullSize; omega
  have hv : Mem.valid_access m .Mint64 sp.b (sp.off + (fullSize sz - 8)) .Writable := by
    constructor
    · intro i h
      apply hs.writable
      simp only [size_chunk] at h
      omega
    · change 8 ∣ sp.off + (fullSize sz - 8)
      unfold fullSize
      omega
  obtain ⟨m₁,hstore⟩ := Mem.valid_access_store _ _ _ _ (.Vptr b pc) hv
  have hf' : sp.fits (fullSize sz) := by unfold Address.fits; omega
  have hhi : fullSize sz - 8 + size_chunk .Mint64 ≤ fullSize sz := by
    simp [size_chunk]
  refine ⟨m₁,?_,?_,⟨?_,ha,?_⟩,Mem.store_unchanged_on _ hstore ?_⟩
  · rw [Address.store hf' _ _ _ _ hn hhi]; exact hstore
  · rw [Address.load hf' _ _ _ hn hhi]; exact Mem.load_store_same _ _ _ _ _ _ hstore
  · simp only [Address.fits,slotBelow]; omega
  · intro i hi
    apply Mem.perm_store_1 _ _ _ _ _ _ hstore
    apply hs.writable
    omega
  · intro i lo hi
    simp only [size_chunk] at hi
    simp [Address.outside,outerSlot]
    omega

/-- Execute a restricted direct-call fragment using the LCC instruction
    semantics. The post-CALL adaptation writes the abstract RA to RSP-8. -/
def runCaller (ge : Asm.genv) (f : Asm.Function) (code : List Instruction)
    (r : regset) (m : Mem) : Outcome :=
  match code with
  | [.Pmovl_ri .RAX _, .Pcall_s _ _] =>
    match straight ge f code r m with
    | .Stuck => .Stuck
    | .Next rs m₁ =>
      match Mem.storev .Mint64 m₁ (pushed rs (.IR .RSP)) (rs .RA) with
      | none => .Stuck
      | some m₂ => .Next (pushed rs) m₂
  | _ => .Stuck

def nextPC (pc : Ptrofs) : Ptrofs := POfs.add (POfs.add pc POfs.one) POfs.one

theorem caller_correct (ge : Asm.genv) (f : Asm.Function) (id : Ident) (sg : Signature)
    (count : Int) (r : regset) (m : Mem) (sp : Address) (sz : Int) (b callee : Block)
    (pc : Ptrofs) (hd : DirectFrame sz) (hs : CallerStack sp sz m)
    (hr : r (.IR .RSP) = sp.ptr (fullSize sz)) (hpc : r .PC = .Vptr b pc)
    (hsym : Genv.find_symbol ge id = some callee) :
    ∃ rs m₁, runCaller ge f (callerCode id sg count) r m = .Next rs m₁ ∧
      rs (.IR .RAX) = .Vint (I32.repr count) ∧ rs .PC = .Vptr callee POfs.zero ∧
      rs (.IR .RSP) = sp.ptr (fullSize sz - 8) ∧
      (∀ t ∈ slots true, rs t.reg = r t.reg) ∧
      Mem.loadv .Mint64 m₁ (sp.ptr (fullSize sz - 8)) = some (.Vptr b (nextPC pc)) ∧
      StackReady sp sz m₁ ∧ Mem.unchanged_on ((outerSlot sp sz).outside 8) m m₁ := by
  let rx := nextinstr_nf (Pregmap.set (.IR .RAX) (.Vint (I32.repr count)) r)
  let rs := Pregmap.set .PC (Genv.symbol_address ge id POfs.zero)
    (Pregmap.set .RA (Val.offset_ptr (rx .PC) POfs.one) rx)
  have hcode : straight ge f (callerCode id sg count) r m = .Next rs m := rfl
  have hsp : pushed rs (.IR .RSP) = sp.ptr (fullSize sz - 8) := by
    change Val.subl (r (.IR .RSP)) _ = _
    rw [hr,minus_ptr]
  have hra : rs .RA = .Vptr b (nextPC pc) := by
    change Val.offset_ptr (Val.offset_ptr (r .PC) _) _ = _
    rw [hpc]
    rfl
  obtain ⟨m₁,hpush,hload,hs₁,hu⟩ := outer_push hd hs b (nextPC pc)
  refine ⟨pushed rs,m₁,?_,rfl,?_,hsp,?_,hload,hs₁,hu⟩
  · unfold callerCode at hcode ⊢
    simp only [runCaller,hcode,hsp,hra,hpush]
  · change Genv.symbol_address ge id POfs.zero = _
    rw [Genv.symbol_address,hsym]
  · simp only [slots,if_true,gpSlots,fpSlots,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    repeat' constructor


private theorem argument_after_call {sp ap : Address} {sz : Int} {m m' : Mem}
    {r r' : regset} {p : Position} {k : Kind} {v : Val} (hp : p.Valid)
    (hr : ∀ t ∈ slots true, r' t.reg = r t.reg)
    (hu : Mem.unchanged_on ((outerSlot sp sz).outside 8) m m')
    (hi : Incoming (areas ap sp (fullSize sz)) p k r m v) :
    Incoming (areas ap sp (fullSize sz)) p k r' m' v := by
  obtain ⟨ht,harg⟩ := hi
  refine ⟨ht,?_⟩
  cases he : p.reg k.ty with
  | some reg =>
    rw [he] at harg
    exact (hr _ (slot_subset _ _ (assigned_slot hp _ [] _ he))).trans harg
  | none =>
    rw [he] at harg
    obtain ⟨hf,hap,hsv,hload,hwide⟩ := harg
    have hw := hp.2.2.2.2.1
    have ha : Apart (p.stackArg (areas ap sp (fullSize sz))) 8 (outerSlot sp sz) 8 :=
      .inr (.inr (by simp only [Position.stackArg,areas,outerSlot]; omega))
    refine ⟨hf,hap,hsv,stack_kept hf ha hu _ _ hload,?_⟩
    intro hi
    obtain ⟨w,hw⟩ := hwide hi
    exact ⟨w,stack_kept hf ha hu _ _ hw⟩

theorem inputs_after_call {sp ap : Address} {sz : Int} {m m' : Mem}
    {r r' : regset} {p : Position} {ks : List Kind} {vs : List Val} (hp : p.Valid)
    (hr : ∀ t ∈ slots true, r' t.reg = r t.reg)
    (hu : Mem.unchanged_on ((outerSlot sp sz).outside 8) m m')
    (hi : Inputs (areas ap sp (fullSize sz)) r m p ks vs) :
    Inputs (areas ap sp (fullSize sz)) r' m' p ks vs := by
  induction hi with
  | nil => exact .nil _
  | cons head _ ih => exact .cons (argument_after_call hp hr hu head) (ih (hp.advance _))

private theorem outer_load {sp : Address} {sz : Int} {m m₀ m₃ : Mem} {ra : Val}
    (hd : DirectFrame sz) (hs : CallerStack sp sz m)
    (hu : Mem.unchanged_on ((slotBelow sp).outside (fullSize sz)) m₀ m₃)
    (hret : Mem.loadv .Mint64 m₀ (sp.ptr (fullSize sz - 8)) = some ra) :
    Mem.loadv .Mint64 m₃ (sp.ptr (fullSize sz - 8)) = some ra := by
  have hf := hs.fit
  simp only [Address.fits,slotBelow] at hf
  have hf' : sp.fits (fullSize sz) := by unfold Address.fits; omega
  have hlo : 0 ≤ fullSize sz - 8 := by
    have := (save_bounds hd).1
    unfold fullSize
    omega
  have hhi : fullSize sz - 8 + size_chunk .Mint64 ≤ fullSize sz := by simp [size_chunk]
  rw [Address.load hf' _ _ _ hlo hhi] at hret ⊢
  apply Mem.load_unchanged_on hu _ hret
  intro i lo _
  exact .inr (.inr (by simp only [slotBelow]; omega))

/-- Resolve the function and first instruction at the post-call PC.
    Genv.find_funct checks the pointer offset is zero. -/
def entryInstruction (ge : Asm.genv) (r : regset) : Option (Asm.Function × Instruction) := do
  let .Internal f ← Genv.find_funct ge (r .PC) | none
  let i ← find_instr 0 f.fn_code
  return (f,i)

/-- Direct variadic call through the last requested retrieval. The caller
    supplies its actual argument locations, stack, current PC and symbol
    resolution. There is no precondition for AL, R10 or stack contents
    at either return-address slot. The outer return PC is still readable. -/
theorem caller_fetches [InternStringOracle] (caller callee : Emitter) (ge : Asm.genv)
    (id : Ident) (sg : Signature) (r : regset) (m : Mem) (sz : Int) (ra link : Ptrofs)
    (sp ap : Address) (b cb : Block) (pc : Ptrofs)
    (ks : List Kind) (rest : List Typ) (vs : List Val)
    (save : Image) (images : Kind → Image) (i64 : Image)
    (hcheck : checkSave save = true) (hfetch : ∀ k ∈ ks, checkFetch k (images k) i64 = true)
    (hargs : proj_sig_args sg = proj_sig_args callee.current_function.fn_sig ++
      (ks.map Kind.ty ++ rest))
    (hv : sg.sig_cc.cc_vararg.isSome = true)
    (hf : callee.current_function.fn_sig.sig_cc.cc_vararg.isSome = true)
    (hd : DirectFrame sz) (hl : LinkFits sz link)
    (p : Position) (hp : p = start.consume (proj_sig_args callee.current_function.fn_sig))
    (hdisp : fullSize sz + p.words * 4 ≤ I32.max_signed)
    (hs : CallerStack sp sz m) (hlocal : LocalCursor ap sp sz link)
    (hr : r (.IR .RSP) = sp.ptr (fullSize sz)) (hpc : r .PC = .Vptr b pc)
    (hsym : Genv.find_symbol ge id = some cb)
    (hfun : Genv.find_funct_ptr ge cb = some (.Internal callee.current_function))
    (hentry : find_instr 0 callee.current_function.fn_code = some (.Pallocframe sz ra link))
    (hin : Inputs (areas ap sp (fullSize sz)) r m p ks vs) :
    ∃ code₀ rs₀ m₀ code₁ rs₁ m₁ code₂ rs₂ m₂ m₃,
      (expand_instruction (.Pcall_s id sg)).run caller = .ok ((),{caller with
        current_code := code₀.reverse ++ caller.current_code}) ∧
      runCaller ge caller.current_function code₀ r m = .Next rs₀ m₀ ∧
      rs₀ .PC = .Vptr cb POfs.zero ∧
      entryInstruction ge rs₀ = some (callee.current_function,.Pallocframe sz ra link) ∧
      (expand_instruction (.Pallocframe sz ra link)).run callee =
        .ok ((),afterFrame callee sz code₁) ∧
      runFrame save ge callee.current_function rs₀ m₀ code₁ = .Next rs₁ m₁ ∧
      (expand_builtin_va_start_elf64 .RDX).run (afterFrame callee sz code₁) =
        .ok ((),{ afterFrame callee sz code₁ with
          current_code := code₂.reverse ++ (afterFrame callee sz code₁).current_code }) ∧
      straight ge callee.current_function code₂ (Pregmap.set (.IR .RDX) (ap.ptr 0) rs₁) m₁ =
        .Next rs₂ m₂ ∧
      runMany images i64 (ap.ptr 0) ks m₂ = some (vs,m₃) ∧
      Updated (areas ap sp (fullSize sz)) (p.consume (ks.map Kind.ty)) m₂ m₃ ∧
      Mem.loadv .Mint64 m₃ (sp.ptr (fullSize sz - 8)) = some (.Vptr b (nextPC pc)) ∧
      Mem.unchanged_on ((slotBelow sp).outside (fullSize sz + 8)) m m₃ := by
  have hfix := expand_caller caller id sg hv _ _ hargs
  rw [← hp] at hfix
  obtain ⟨rs₀,m₀,hcall,hal,hpc',hsp,hregs,hret,hs₀,hu⟩ :=
    caller_correct ge caller.current_function id sg (p.consume (ks.map Kind.ty ++ rest)).fp
      r m sp sz b cb pc hd hs hr hpc hsym
  have hpv : p.Valid := by rw [hp]; exact start_valid.consume _
  have hi := inputs_after_call hpv hregs hu hin
  obtain ⟨code₁,rs₁,m₁,code₂,rs₂,m₂,m₃,hem₁,hrun₁,hem₂,hrun₂,hex,hup,hu'⟩ :=
    frame_fetches callee ge rs₀ m₀ sz ra link sp ap cb POfs.zero p ks rest vs
      save images i64 hcheck hfetch hp hf hd hl hdisp hs₀ hlocal hsp hpc' hal hi
  refine ⟨_,rs₀,m₀,code₁,rs₁,m₁,code₂,rs₂,m₂,m₃,hfix,hcall,hpc',?_,hem₁,hrun₁,hem₂,
    hrun₂,hex,hup,outer_load hd hs hu' hret,?_⟩
  · simp only [entryInstruction,hpc',Genv.find_funct_find_funct_ptr,hfun,Option.bind_eq_bind,
      Option.bind_some,hentry,Option.pure_def]
  have hlo := (save_bounds hd).1
  refine Mem.unchanged_on_trans (Mem.unchanged_on_implies _ _ _ _ hu ?_)
    (Mem.unchanged_on_implies _ _ _ _ hu' ?_)
  all_goals
    intro blk i ho _
    simp only [Address.outside,slotBelow,outerSlot,fullSize] at ho ⊢
    rcases ho with ho | ho | ho
    · exact .inl ho
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (by omega))

end LCC.Runtime.X86.Vararg
