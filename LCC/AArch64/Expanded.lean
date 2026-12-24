/-
  Execution of expanded AArch64 assembly.

  Every frame lives in one stack block of a fixed size, allocated before
  `main` starts; no instruction allocates or frees memory. On top of
  `Asm.exec_instr` this gives meaning to load/store pair, writeback
  addressing and the instructions that only expansion introduces, and it
  takes meaning away from the frame pseudo-instructions. A memory access
  through a stack pointer that is not 16-aligned is stuck: hardware checks
  this alignment, and the pre-expansion model has no notion of it.

  The program counter is the position of an instruction in the code, as in
  `Asm`. Return addresses are different: they are values that a program can
  store and compute with, so they are byte offsets, as on hardware.

  Some builtins are specified rather than executed: `__builtin_memcpy_aligned`,
  volatile loads and stores, and those to which CompCert gives no meaning
  (`extraBuiltins`). Expansion leaves the builtin as a mark in front of its
  code; the mark has the effect that the semantics of external functions gives
  to it, and control passes over the code. That this code does what the mark
  says is a matter for the level below.

  Not modelled: the size limit of the stack is a parameter, condition flags
  set by nothing in the expansion, and hardware effects of `Pnop`.
-/
import LCC.AArch64.AsmStep
import LCC.AArch64.Expand

namespace LCC.AArch64.Expanded
open Asm

/-! ## Values of the instructions that only expansion introduces -/

def byteswap32 (n : Int32) : Int32 := I32.repr (decode_int (encode_int 4 (I32.unsigned n)).reverse)
def byteswap64 (n : Int64) : Int64 := I64.repr (decode_int (encode_int 8 (I64.unsigned n)).reverse)

/-- Swap the two bytes of every halfword. -/
def halfswap {w : Nat} (n : BitVec w) (mask : BitVec w) : BitVec w :=
  ((n >>> 8) &&& mask) ||| ((n &&& mask) <<< 8)

def onInt (f : Int32 → Int32) : Val → Val
  | .Vint n => .Vint (f n)
  | _ => .Vundef

def onLong (f : Int64 → Int64) : Val → Val
  | .Vlong n => .Vlong (f n)
  | _ => .Vundef

def onSize (sz : Isize) (f : Int32 → Int32) (g : Int64 → Int64) : Val → Val :=
  match sz with
  | .W => onInt f
  | .X => onLong g

/-- `z + x * y` with one rounding, for FMADD and its negated forms. -/
def fused (sz : Fsize) (negProduct negAddend : Bool) (x y z : Val) : Val :=
  match sz, x, y, z with
  | .D, .Vfloat x, .Vfloat y, .Vfloat z =>
    .Vfloat (FP64.fma (if negProduct then Float.neg x else x) y (if negAddend then Float.neg z else z))
  | .S, .Vsingle x, .Vsingle y, .Vsingle z =>
    .Vsingle (FP32.fma (if negProduct then Float32'.neg x else x) y
      (if negAddend then Float32'.neg z else z))
  | _, _, _, _ => .Vundef

/-- FMAX and FMIN. Nothing uses them with single precision. -/
def extreme (sz : Fsize) (max : Bool) (x y : Val) : Val :=
  match sz with
  | .D => FP64.lift (extreme64 max) x y
  | .S => .Vundef

def fsqrt : Fsize → Val → Val
  | .D, .Vfloat x => .Vfloat (FP64.sqrt x)
  | .S, .Vsingle x => .Vsingle (FP32.sqrt x)
  | _, _ => .Vundef

/-! ## Memory accesses -/

/-- The accessed address and the registers after writeback. -/
def address (rel : Relocation) (ge : Genv) (a : Asm.Addressing) (rs : Regset) : Val × Regset :=
  match a with
  | .ADpreincr b n =>
    let v := Val.addl (rs (preg_of_iregsp b)) (.Vlong n)
    (v, set rs (preg_of_iregsp b) v)
  | .ADpostincr b n =>
    let v := rs (preg_of_iregsp b)
    (v, set rs (preg_of_iregsp b) (Val.addl v (.Vlong n)))
  | a => (Asm.eval_addressing rel ge a rs, rs)

def writesBack : Asm.Addressing → Option Preg
  | .ADpreincr b _ | .ADpostincr b _ => some (preg_of_iregsp b)
  | _ => none

def load (rel : Relocation) (ge : Genv) (chunk : MemoryChunk) (a : Asm.Addressing) (r : Preg)
    (rs : Regset) (m : Mem) : Outcome :=
  if writesBack a = some r then .Stuck else
  let (v, rs') := address rel ge a rs
  match Mem.loadv chunk m v with
  | some x => .Next (write rs' r x) m
  | none => .Stuck

def store (rel : Relocation) (ge : Genv) (chunk : MemoryChunk) (a : Asm.Addressing) (r : Preg)
    (rs : Regset) (m : Mem) : Outcome :=
  if writesBack a = some r then .Stuck else
  let (v, rs') := address rel ge a rs
  match Mem.storev chunk m v (rs r) with
  | some m' => .Next (nextinstr rs') m'
  | none => .Stuck

/-- LDP and STP access two consecutive 64-bit words, lower address first. -/
def loadPair (rel : Relocation) (ge : Genv) (a : Asm.Addressing) (r₁ r₂ : Preg)
    (rs : Regset) (m : Mem) : Outcome :=
  if r₁ = r₂ ∨ writesBack a = some r₁ ∨ writesBack a = some r₂ then .Stuck else
  let (v, rs') := address rel ge a rs
  match Mem.loadv .Mint64 m v, Mem.loadv .Mint64 m (Val.addl v (.Vlong 8)) with
  | some x, some y => .Next (write (set rs' r₁ x) r₂ y) m
  | _, _ => .Stuck

def storePair (rel : Relocation) (ge : Genv) (a : Asm.Addressing) (r₁ r₂ : Preg)
    (rs : Regset) (m : Mem) : Outcome :=
  if writesBack a = some r₁ ∨ writesBack a = some r₂ then .Stuck else
  let (v, rs') := address rel ge a rs
  match Mem.storev .Mint64 m v (rs r₁) with
  | none => .Stuck
  | some m₁ =>
    match Mem.storev .Mint64 m₁ (Val.addl v (.Vlong 8)) (rs r₂) with
    | none => .Stuck
    | some m₂ => .Next (nextinstr rs') m₂

/-! ## Instructions -/

/-- The addressing mode of a memory instruction. -/
def accessOf : Instruction → Option Asm.Addressing
  | .Pldrw _ a | .Pldrw_a _ a | .Pldrx _ a | .Pldrx_a _ a | .Pldrb _ _ a | .Pldrsb _ _ a
  | .Pldrh _ _ a | .Pldrsh _ _ a | .Pldrzw _ a | .Pldrsw _ a | .Pldp _ _ a
  | .Pstrw _ a | .Pstrw_a _ a | .Pstrx _ a | .Pstrx_a _ a | .Pstrb _ a | .Pstrh _ a | .Pstp _ _ a
  | .Pldrs _ a | .Pldrd _ a | .Pldrd_a _ a | .Pstrs _ a | .Pstrd _ a | .Pstrd_a _ a => some a
  | _ => none

def baseOf : Asm.Addressing → Iregsp
  | .ADimm b _ | .ADreg b _ | .ADlsl b _ _ | .ADsxt b _ _ | .ADuxt b _ _ | .ADadr b _ _
  | .ADpostincr b _ | .ADpreincr b _ => b

/-- The instruction addresses memory through the stack pointer. -/
def usesSP (i : Instruction) : Bool :=
  match accessOf i with
  | some a => baseOf a == .XSP
  | none => false

/-- The stack block itself is 16-aligned. -/
def Aligned : Val → Prop
  | .Vptr _ ofs => POfs.unsigned ofs % 16 = 0
  | _ => False

/-- The first instruction at a byte offset. -/
def position : Code → Nat → Option Nat
  | _, 0 => some 0
  | [], _ + 1 => none
  | i :: c, n => if n < Expand.byteSize i then none else (position c (n - Expand.byteSize i)).map (· + 1)

def isCall : Instruction → Bool
  | .Pbl .. | .Pblr .. => true
  | _ => false

/-- Control enters a function at its start and after its calls. -/
def entryPoint (c : Code) : Nat → Bool
  | 0 => true
  | n + 1 => (c[n]?).any isCall

/-- The program counter after a jump to a code address. Addresses of external
    functions stay as they are; a jump into the middle of a function that is
    not a return has no meaning. -/
def enter (ge : Genv) (v : Val) : Val :=
  match v with
  | .Vptr b ofs =>
    match LCC.Genv.find_funct_ptr ge b with
    | some (.Internal f) =>
      match position f.fn_code (POfs.unsigned ofs).toNat with
      | some n => if entryPoint f.fn_code n then .Vptr b (POfs.repr n) else .Vundef
      | none => .Vundef
    | _ => v
  | _ => v

/-- The address of the instruction after the one at a program counter. -/
def returnAddress (f : Function) : Val → Val
  | .Vptr b ofs => .Vptr b (POfs.repr (Expand.bytes (f.fn_code.take ((POfs.unsigned ofs).toNat + 1))))
  | _ => .Vundef

def exec (rel : Relocation) (ge : Genv) (f : Function) (i : Instruction)
    (rs : Regset) (m : Mem) : Outcome :=
  match i with
  | .Pallocframe .. | .Pfreeframe .. => .Stuck
  | .Pbl id _ => .Next (set (set rs (.IR .X30) (returnAddress f (rs .PC))) .PC
      (enter ge (LCC.Genv.symbol_address ge id 0))) m
  | .Pblr r _ => .Next (set (set rs (.IR .X30) (returnAddress f (rs .PC))) .PC (enter ge (rs (.IR r)))) m
  | .Pbs id _ => .Next (set rs .PC (enter ge (LCC.Genv.symbol_address ge id 0))) m
  | .Pbr r _ | .Pret r => .Next (set rs .PC (enter ge (rs (.IR r)))) m
  | .Pldp r₁ r₂ a => loadPair rel ge a (.IR r₁) (.IR r₂) rs m
  | .Pstp r₁ r₂ a => storePair rel ge a (.IR r₁) (.IR r₂) rs m
  | .Pldrx r a => load rel ge .Mint64 a (.IR r) rs m
  | .Pldrw r a => load rel ge .Mint32 a (.IR r) rs m
  | .Pldrh .W r a => load rel ge .Mint16unsigned a (.IR r) rs m
  | .Pldrb .W r a => load rel ge .Mint8unsigned a (.IR r) rs m
  | .Pstrx r a => store rel ge .Mint64 a (.IR r) rs m
  | .Pstrw r a => store rel ge .Mint32 a (.IR r) rs m
  | .Pstrh r a => store rel ge .Mint16unsigned a (.IR r) rs m
  | .Pstrb r a => store rel ge .Mint8unsigned a (.IR r) rs m
  | .Pcls sz rd r => .Next (write rs (.IR rd) (onSize sz leadingSigns leadingSigns (rs (.IR r)))) m
  | .Pclz sz rd r => .Next (write rs (.IR rd) (onSize sz BitVec.clz BitVec.clz (rs (.IR r)))) m
  | .Prev sz rd r => .Next (write rs (.IR rd) (onSize sz byteswap32 byteswap64 (rs (.IR r)))) m
  | .Prev16 sz rd r =>
    .Next (write rs (.IR rd) (onSize sz (halfswap · 0x00ff00ff#32)
      (halfswap · 0x00ff00ff00ff00ff#64) (rs (.IR r)))) m
  | .Prbit sz rd r => .Next (write rs (.IR rd) (onSize sz BitVec.reverse BitVec.reverse (rs (.IR r)))) m
  | .Pfsqrt sz rd r => .Next (write rs (.FR rd) (fsqrt sz (rs (.FR r)))) m
  | .Pfmadd sz rd r₁ r₂ r₃ =>
    .Next (write rs (.FR rd) (fused sz false false (rs (.FR r₁)) (rs (.FR r₂)) (rs (.FR r₃)))) m
  | .Pfmsub sz rd r₁ r₂ r₃ =>
    .Next (write rs (.FR rd) (fused sz true false (rs (.FR r₁)) (rs (.FR r₂)) (rs (.FR r₃)))) m
  | .Pfnmadd sz rd r₁ r₂ r₃ =>
    .Next (write rs (.FR rd) (fused sz true true (rs (.FR r₁)) (rs (.FR r₂)) (rs (.FR r₃)))) m
  | .Pfnmsub sz rd r₁ r₂ r₃ =>
    .Next (write rs (.FR rd) (fused sz false true (rs (.FR r₁)) (rs (.FR r₂)) (rs (.FR r₃)))) m
  | .Pfmax sz rd r₁ r₂ => .Next (write rs (.FR rd) (extreme sz true (rs (.FR r₁)) (rs (.FR r₂)))) m
  | .Pfmin sz rd r₁ r₂ => .Next (write rs (.FR rd) (extreme sz false (rs (.FR r₁)) (rs (.FR r₂)))) m
  | .Pnop | .Pcfi_adjust _ => .Next (nextinstr rs) m
  | i => exec_instr rel ge f i rs m

/-! ## Whole programs -/

/-- Builtins that expansion leaves in the code. Some stand for text that the
    printer emits, the others for the code after them. Their events come from
    the external semantics. -/
def kept : ExternalFunction → Bool
  | .EF_annot .. | .EF_debug .. | .EF_inline_asm .. => true
  | ef => Expand.specified ef

/-- The program counter moves over a mark and the `n` instructions of its body. -/
def pass (n : Nat) (rs : Regset) : Regset :=
  set rs .PC (Val.offset_ptr (rs .PC) (POfs.repr (n + 1)))

/-- Bytes of stack that every library function may use. -/
def libraryStack : Int := 65536

/-- Memory when a library function starts. The stack below the stack pointer
    is its own: what earlier calls left there is no longer defined. -/
def yield (sp : Val) (m : Mem) : Option Mem :=
  match sp with
  | .Vptr b ofs =>
    if libraryStack ≤ POfs.unsigned ofs then
      Mem.storebytes m b 0 (List.replicate (POfs.unsigned ofs).toNat .Undef)
    else none
  | _ => none

theorem pass_zero (rs : Regset) : pass 0 rs = nextinstr rs := rfl

inductive Step [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation) (ge : Genv) :
    State → Trace → State → Prop where
  | internal (b : Block) (ofs : Ptrofs) (f : Function) (i : Instruction)
      (rs : Regset) (m : Mem) (rs' : Regset) (m' : Mem)
      (hpc : rs .PC = .Vptr b ofs)
      (hfun : LCC.Genv.find_funct_ptr ge b = some (.Internal f))
      (hinstr : find_instr (POfs.unsigned ofs) f.fn_code = some i)
      (haligned : usesSP i = true → Aligned (rs .SP))
      (hexec : exec rel ge f i rs m = .Next rs' m') :
      Step abi rel ge (.State rs m) E0 (.State rs' m')
  | builtin (b : Block) (ofs : Ptrofs) (f : Function) (ef : ExternalFunction)
      (args : List (BuiltinArg Preg)) (res : BuiltinRes Preg) (rs : Regset) (m : Mem)
      (vargs : List Val) (t : Trace) (vres : Val) (rs' : Regset) (m' : Mem) (lbl : Label) (body : Code)
      (hpc : rs .PC = .Vptr b ofs)
      (hfun : LCC.Genv.find_funct_ptr ge b = some (.Internal f))
      (hinstr : find_instr (POfs.unsigned ofs) f.fn_code = some (.Pbuiltin ef args res))
      (hkept : kept ef = true)
      (hbody : Expand.builtinBody lbl ef args res = .ok body)
      (hcode : body <+: f.fn_code.drop ((POfs.unsigned ofs).toNat + 1))
      (haligned : Expand.specified ef = true → Aligned (rs .SP))
      (hargs : EvalBuiltinArgs (LCC.Genv.to_senv ge) rs (rs .SP) m args vargs)
      (hext : external_call ef (LCC.Genv.to_senv ge) vargs m t vres m')
      (hrs : rs' = pass body.length (set_res res vres
        (undef_regs (.IR .X16 :: .IR .X30 :: (destroyed_by_builtin ef).map preg_of) rs))) :
      Step abi rel ge (.State rs m) t (.State rs' m')
  | external (b : Block) (ef : ExternalFunction) (args : List Val) (result : Val)
      (rs : Regset) (m m₁ : Mem) (t : Trace) (rs' : Regset) (m' : Mem)
      (hpc : rs .PC = .Vptr b POfs.zero)
      (hfun : LCC.Genv.find_funct_ptr ge b = some (.External ef))
      (haligned : Aligned (rs .SP))
      (hargs : extcall_arguments abi rs m (ef_sig ef) args)
      (hstack : yield (rs .SP) m = some m₁)
      (hext : external_call ef (LCC.Genv.to_senv ge) args m₁ t result m')
      (hrs : rs' = set (set_pair (loc_external_result (ef_sig ef)) result
        (undef_caller_save_regs rs)) .PC (enter ge (rs (.IR .X30)))) :
      Step abi rel ge (.State rs m) t (.State rs' m')

/-- The place in the start-up code from which `main` is called, and to which
    it returns. It is an address outside the program, so for the program it is
    a number. By default this is 0, CompCert's null pointer. -/
class _root_.LCC.AArch64.Caller where
  address : Int64

instance (priority := low) _root_.LCC.AArch64.Caller.null : Caller := ⟨0⟩

/-- `size` bytes of stack, with the stack pointer at its upper end. -/
inductive InitialState [Caller] (size : Int) (p : Asm.Program) : State → Prop where
  | intro (m₀ m : Mem) (stk : Block)
      (hmem : LCC.Genv.init_mem p = some m₀) (hstack : Mem.alloc m₀ 0 size = (m, stk)) :
      InitialState size p (.State (set (set (set (fun _ => .Vundef) .PC
        (LCC.Genv.symbol_address (LCC.Genv.globalenv p) p.prog_main POfs.zero))
        (.IR .X30) (.Vlong Caller.address)) .SP (.Vptr stk (POfs.repr size))) m)

/-- `main` has returned. -/
inductive FinalState [Caller] : State → Int32 → Prop where
  | intro (rs : Regset) (m : Mem) (r : Int32) (hpc : rs .PC = .Vlong Caller.address) (hresult : rs (.IR .X0) = .Vint r) :
      FinalState (.State rs m) r

def semantics [Caller] [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation) (size : Int)
    (p : Asm.Program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv (Step abi rel) (InitialState size p) FinalState (LCC.Genv.globalenv p)

/-! ## Code addresses -/

theorem _root_.LCC.AArch64.Expand.builtinBody_length {l l' : Label} {ef : ExternalFunction}
    {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg} {c c' : Code}
    (h : Expand.builtinBody l ef args res = .ok c) (h' : Expand.builtinBody l' ef args res = .ok c') :
    c.length = c'.length := by
  have e : Expand.builtinBody l ef args res = Expand.builtinBody l' ef args res ∨
      ∃ sz al dst src, ef = .EF_memcpy sz al ∧ args = [dst, src] ∧ ¬ sz < 64 := by
    unfold Expand.builtinBody
    split <;> try exact .inl rfl
    all_goals split <;> try exact .inl rfl
    split
    · exact .inl rfl
    · exact .inr ⟨_, _, _, _, rfl, rfl, by assumption⟩
  rcases e with e | ⟨sz, al, dst, src, rfl, rfl, big⟩
  · cases h.symm.trans (e.trans h')
    rfl
  · simp only [Expand.builtinBody, if_neg big, Expand.memcpyBig, Res.bind_def] at h h'
    cases hs : Expand.memcpy_big_arg src .X30 <;> simp only [hs, Res.bind] at h h' <;> try contradiction
    cases hd : Expand.memcpy_big_arg dst .X14 <;> simp only [hd] at h h' <;> try contradiction
    cases h
    cases h'
    simp [Expand.copyLoop]

theorem position_zero (c : Code) : position c 0 = some 0 := by cases c <;> rfl

theorem position_cons {n : Nat} (i : Instruction) (c : Code) (h : 0 < n) : position (i :: c) n =
    if n < Expand.byteSize i then none else (position c (n - Expand.byteSize i)).map (· + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  rw [position]
  simp

theorem bytes_append (a b : Code) : Expand.bytes (a ++ b) = Expand.bytes a + Expand.bytes b := by
  induction a with
  | nil => simp [Expand.bytes]
  | cons i a ih => simp only [List.cons_append, Expand.bytes, ih]; omega

theorem position_append (pre : Code) (i : Instruction) (suf : Code) (h : 0 < Expand.byteSize i) :
    position (pre ++ i :: suf) (Expand.bytes (pre ++ [i])) = some (pre.length + 1) := by
  rw [bytes_append]
  simp only [Expand.bytes, Nat.add_zero]
  induction pre with
  | nil => rw [List.nil_append, position_cons _ _ (by omega), if_neg (by simp [Expand.bytes]),
      Expand.bytes, Nat.zero_add, Nat.sub_self, position_zero]; rfl
  | cons j pre ih =>
    rw [List.cons_append, position_cons _ _ (by omega), if_neg (by simp only [Expand.bytes]; omega),
      Expand.bytes, show Expand.byteSize j + Expand.bytes pre + Expand.byteSize i - Expand.byteSize j =
        Expand.bytes pre + Expand.byteSize i by omega, ih]
    rfl

theorem isCall_size {i : Instruction} (h : isCall i = true) : 0 < Expand.byteSize i := by
  cases i <;> first | contradiction | exact Nat.zero_lt_succ 3

theorem entryPoint_append (pre : Code) (i : Instruction) (suf : Code) (h : isCall i = true) :
    entryPoint (pre ++ i :: suf) (pre.length + 1) = true := by
  simp [entryPoint, h]

theorem enter_function (ge : Genv) (b : Block) : enter ge (.Vptr b POfs.zero) = .Vptr b POfs.zero := by
  simp only [enter]
  split
  · rw [show (POfs.unsigned POfs.zero).toNat = 0 from rfl, position_zero]
    rfl
  · rfl

/-! ## Determinacy -/

/-- One step fetches at most one instruction or external function. -/
private theorem same_code {ge : Genv} {rs : Regset} {b b' : Block} {ofs ofs' : Ptrofs}
    {fd fd' : Fundef Function} (h : rs .PC = .Vptr b ofs) (h' : rs .PC = .Vptr b' ofs')
    (f : LCC.Genv.find_funct_ptr ge b = some fd) (f' : LCC.Genv.find_funct_ptr ge b' = some fd') :
    ofs = ofs' ∧ fd = fd' := by
  obtain ⟨rfl, rfl⟩ := Val.Vptr.inj (h.symm.trans h')
  exact ⟨rfl, Option.some.inj (f.symm.trans f')⟩

private theorem exec_builtin (rel : Relocation) (ge : Genv) (f : Function) (rs : Regset) (m : Mem)
    (ef : ExternalFunction) (args : List (BuiltinArg Preg)) (res : BuiltinRes Preg) :
    exec rel ge f (.Pbuiltin ef args res) rs m = .Stuck := rfl

private theorem step_determ [ExternalCalls] {abi : Archi.AbiKind} {rel : Relocation} {ge : Genv}
    {s s₁ s₂ : State} {t₁ t₂ : Trace} (h₁ : Step abi rel ge s t₁ s₁) (h₂ : Step abi rel ge s t₂ s₂) :
    MatchTraces (LCC.Genv.to_senv ge) t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂) := by
  cases h₁ with
  | internal b ofs f i rs m rs' m' pc fn ins _ ex =>
    cases h₂ with
    | internal _ _ _ _ _ _ _ _ pc' fn' ins' _ ex' =>
      obtain ⟨rfl, h⟩ := same_code pc pc' fn fn'
      cases h
      cases ins.symm.trans ins'
      cases ex.symm.trans ex'
      exact ⟨.match_traces_E0, fun _ => rfl⟩
    | builtin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pc' fn' ins' _ _ _ _ _ _ _ =>
      obtain ⟨rfl, h⟩ := same_code pc pc' fn fn'
      cases h
      cases ins.symm.trans ins'
      cases ex
    | external _ _ _ _ _ _ _ _ _ _ pc' fn' _ _ _ _ _ =>
      cases (same_code pc pc' fn fn').2
  | builtin b ofs f ef args res rs m vargs t v rs' m' lbl body pc fn ins _ hb _ _ ha hc hr =>
    cases h₂ with
    | internal _ _ _ _ _ _ _ _ pc' fn' ins' _ ex' =>
      obtain ⟨rfl, h⟩ := same_code pc pc' fn fn'
      cases h
      cases ins.symm.trans ins'
      cases ex'
    | builtin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pc' fn' ins' _ hb' _ _ ha' hc' hr' =>
      obtain ⟨rfl, h⟩ := same_code pc pc' fn fn'
      cases h
      cases ins.symm.trans ins'
      cases eval_builtin_args_determ ha ha'
      obtain ⟨tm, eq⟩ := (external_call_spec ef).ec_determ _ _ _ _ _ _ _ _ _ hc hc'
      refine ⟨tm, fun ht => ?_⟩
      obtain ⟨rfl, rfl⟩ := eq ht
      rw [hr, hr', Expand.builtinBody_length hb hb']
    | external _ _ _ _ _ _ _ _ _ _ pc' fn' _ _ _ _ _ =>
      cases (same_code pc pc' fn fn').2
  | external b ef args v rs m m₁ t rs' m' pc fn _ ha hy hc hr =>
    cases h₂ with
    | internal _ _ _ _ _ _ _ _ pc' fn' _ _ _ => cases (same_code pc pc' fn fn').2
    | builtin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pc' fn' _ _ _ _ _ _ _ _ => cases (same_code pc pc' fn fn').2
    | external _ _ _ _ _ _ _ _ _ _ pc' fn' _ ha' hy' hc' hr' =>
      obtain ⟨_, h⟩ := same_code pc pc' fn fn'
      cases h
      cases hy.symm.trans hy'
      cases extcall_arguments_determ abi rs m _ _ _ ha ha'
      obtain ⟨tm, eq⟩ := (external_call_spec ef).ec_determ _ _ _ _ _ _ _ _ _ hc hc'
      refine ⟨tm, fun ht => ?_⟩
      obtain ⟨rfl, rfl⟩ := eq ht
      rw [hr, hr']

theorem semantics_determinate [Caller] [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation) (size : Int)
    (p : Asm.Program) : Smallstep.Determinate (semantics abi rel size p) := by
  constructor
  · exact fun _ _ _ _ _ h h' => step_determ h h'
  · intro s t s' h
    cases h with
    | internal => simp [E0]
    | builtin _ _ _ ef _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc _ =>
      exact (external_call_spec ef).ec_trace_length _ _ _ _ _ _ hc
    | external _ ef _ _ _ _ _ _ _ _ _ _ _ _ _ hc _ =>
      exact (external_call_spec ef).ec_trace_length _ _ _ _ _ _ hc
  · intro s₁ s₂ h₁ h₂
    cases h₁ with
    | intro m₀ m stk hm ha =>
      cases h₂ with
      | intro m₀' m' stk' hm' ha' =>
        cases LCC.Genv.init_mem_determ p hm hm'
        cases ha.symm.trans ha'
        rfl
  · intro s r final t s' h
    cases final
    cases h <;> simp_all [Vnullptr, LCC.Archi.ptr64]
  · intro s r r' h h'
    cases h
    cases h'
    simp_all

end LCC.AArch64.Expanded
