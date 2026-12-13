/-
  LCC — Lean C Compiler
  A concrete IA32 scalar instruction subset. It embeds in x86/Asm.v syntax
  without using LCC.Asm's 64-bit pointer semantics. Execution observes only
  the registers, word stack and return address used by leaf code. No branches.
  Memory outside the stack is inaccessible.
-/
import LCC.X86_32.Stack
import LCC.X86_32.Compare

namespace LCC.X86_32

/-- Stack extent measured from ESP upwards. None marks fresh, uninitialised
    storage. Byte displacements on these instructions are multiples of four. -/
abbrev Stack := List (Option Int32)

def initStack (args : List Scalar) (ret : Int32) (tail : Stack) : Stack :=
  some ret :: ((pack args).map some ++ tail)

structure State where
  ax : Int32 := 0
  cx : Int32 := 0
  dx : Int32 := 0
  /-- ADD, SUB and NEG can supply a usable carry or borrow.
      MOV preserves it. Other flag writers discard it. -/
  carry : Option Int32 := none
  /-- Only the comparison flags in this register map are observable.
      An integer flag writer invalidates any previous comparison. -/
  comparison : Option Asm.regset := none
  xmm0 : Val := .Vundef
  xmm1 : Val := .Vundef
  st0 : Val := .Vundef
  stack : Stack

/-- The actual instruction encodings used for arithmetic all have implicit
    destinations EAX or XMM0 and second source ECX or XMM1. -/
inductive Arithmetic where
  | addl | subl | imull | andl | orl | xorl
  | addss | subss | mulss | divss
  | addsd | subsd | mulsd | divsd
  deriving DecidableEq, Repr

def Arithmetic.typ : Arithmetic → Typ
  | .addl | .subl | .imull | .andl | .orl | .xorl => .Tint
  | .addss | .subss | .mulss | .divss => .Tsingle
  | .addsd | .subsd | .mulsd | .divsd => .Tfloat

def Arithmetic.eval (s : State) : Arithmetic → State
  | .addl => { s with ax := I32.add s.ax s.cx, comparison := none, carry := some (I32.add_carry s.ax s.cx I32.zero) }
  | .subl => { s with ax := I32.sub s.ax s.cx, comparison := none, carry := some (I32.sub_borrow s.ax s.cx I32.zero) }
  | .imull => { s with ax := I32.mul s.ax s.cx, comparison := none, carry := none }
  | .andl => { s with ax := I32.and s.ax s.cx, comparison := none, carry := none }
  | .orl => { s with ax := I32.or s.ax s.cx, comparison := none, carry := none }
  | .xorl => { s with ax := I32.xor s.ax s.cx, comparison := none, carry := none }
  | .addss => { s with xmm0 := Val.addfs s.xmm0 s.xmm1 }
  | .subss => { s with xmm0 := Val.subfs s.xmm0 s.xmm1 }
  | .mulss => { s with xmm0 := Val.mulfs s.xmm0 s.xmm1 }
  | .divss => { s with xmm0 := Val.divfs s.xmm0 s.xmm1 }
  | .addsd => { s with xmm0 := Val.addf s.xmm0 s.xmm1 }
  | .subsd => { s with xmm0 := Val.subf s.xmm0 s.xmm1 }
  | .mulsd => { s with xmm0 := Val.mulf s.xmm0 s.xmm1 }
  | .divsd => { s with xmm0 := Val.divf s.xmm0 s.xmm1 }

/-- Word displacements in the constructors are scaled to bytes by `addr`.
    `sub8` and `add8` reserve/release two words. Return is encoded by the
    enclosing function and consumes one more word from the stack. -/
inductive Insn where
  | constA (n : Int32) | constD (n : Int32)
  | loadA (ofs : Nat) | loadD (ofs : Nat)
  | loadS (ofs : Nat) | loadF (ofs : Nat)
  | storeA | storeD | storeS | storeF
  | loadC | reloadS | reloadF | flds | fldl
  | sub8 | add8
  | loadHighC | adcD | sbbD | andD | orD | xorD
  | cmpl | setcc (cond : Asm.Testcond) | setccC (cond : Asm.Testcond)
  | comiss | comisd | comissRev | comisdRev
  | imulD | imulC | addD | mulAC
  | negA | adcZeroD | negD | notA | notD | cltd
  | movzbl | movsbl | movzwl | movswl
  | cvtsd2ss | cvtss2sd | cvtsi2sd | cvtsi2ss
  | arith (op : Arithmetic)
  deriving DecidableEq, Repr

abbrev Code := List Insn

def addr (n : Nat) : Asm.Addrmode := .Addrmode (some .RSP) none (.inl (4 * (n : Int)))

def Arithmetic.asm : Arithmetic → Asm.Instruction
  | .addl => .Paddl_rr .RAX .RCX
  | .subl => .Psubl_rr .RAX .RCX
  | .imull => .Pimull_rr .RAX .RCX
  | .andl => .Pandl_rr .RAX .RCX
  | .orl => .Porl_rr .RAX .RCX
  | .xorl => .Pxorl_rr .RAX .RCX
  | .addss => .Padds_ff .XMM0 .XMM1
  | .subss => .Psubs_ff .XMM0 .XMM1
  | .mulss => .Pmuls_ff .XMM0 .XMM1
  | .divss => .Pdivs_ff .XMM0 .XMM1
  | .addsd => .Paddd_ff .XMM0 .XMM1
  | .subsd => .Psubd_ff .XMM0 .XMM1
  | .mulsd => .Pmuld_ff .XMM0 .XMM1
  | .divsd => .Pdivd_ff .XMM0 .XMM1

def Insn.asm : Insn → Asm.Instruction
  | .constA n => .Pmovl_ri .RAX n
  | .constD n => .Pmovl_ri .RDX n
  | .loadA n => .Pmovl_rm .RAX (addr n)
  | .loadD n => .Pmovl_rm .RDX (addr n)
  | .loadS n => .Pmovss_fm .XMM0 (addr n)
  | .loadF n => .Pmovsd_fm .XMM0 (addr n)
  | .storeA => .Pmovl_mr (addr 0) .RAX
  | .storeD => .Pmovl_mr (addr 1) .RDX
  | .storeS => .Pmovss_mf (addr 0) .XMM0
  | .storeF => .Pmovsd_mf (addr 0) .XMM0
  | .loadC => .Pmovl_rm .RCX (addr 0)
  | .reloadS => .Pmovss_fm .XMM1 (addr 0)
  | .reloadF => .Pmovsd_fm .XMM1 (addr 0)
  | .flds => .Pflds_m (addr 0)
  | .fldl => .Pfldl_m (addr 0)
  | .sub8 => .Psubl_ri .RSP 8
  | .add8 => .Paddl_ri .RSP 8
  | .loadHighC => .Pmovl_rm .RCX (addr 1)
  | .adcD => .Padcl_rr .RDX .RCX
  | .sbbD => .Psbbl_rr .RDX .RCX
  | .andD => .Pandl_rr .RDX .RCX
  | .orD => .Porl_rr .RDX .RCX
  | .xorD => .Pxorl_rr .RDX .RCX
  | .cmpl => .Pcmpl_rr .RAX .RCX
  | .setcc c => .Psetcc c .RAX
  | .setccC c => .Psetcc c .RCX
  | .comiss => .Pcomiss_ff .XMM0 .XMM1
  | .comisd => .Pcomisd_ff .XMM0 .XMM1
  | .comissRev => .Pcomiss_ff .XMM1 .XMM0
  | .comisdRev => .Pcomisd_ff .XMM1 .XMM0
  | .imulD => .Pimull_rr .RDX .RCX
  | .imulC => .Pimull_rr .RCX .RAX
  | .addD => .Paddl_rr .RDX .RCX
  | .mulAC => .Pmull_r .RCX
  | .negA => .Pnegl .RAX
  | .adcZeroD => .Padcl_ri .RDX I32.zero
  | .negD => .Pnegl .RDX
  | .notA => .Pnotl .RAX
  | .notD => .Pnotl .RDX
  | .cltd => .Pcltd
  | .movzbl => .Pmovzb_rr .RAX .RAX
  | .movsbl => .Pmovsb_rr .RAX .RAX
  | .movzwl => .Pmovzw_rr .RAX .RAX
  | .movswl => .Pmovsw_rr .RAX .RAX
  | .cvtsd2ss => .Pcvtsd2ss_ff .XMM0 .XMM0
  | .cvtss2sd => .Pcvtss2sd_ff .XMM0 .XMM0
  | .cvtsi2sd => .Pcvtsi2sd_fr .XMM0 .RAX
  | .cvtsi2ss => .Pcvtsi2ss_fr .XMM0 .RAX
  | .arith op => op.asm

def Insn.encodable : Insn → Bool
  | .loadA n | .loadD n | .loadS n | .loadF n => decide (4 * n ≤ 2147483647)
  | _ => true

def read32 : Stack → Option Int32
  | some x :: _ => some x
  | _ => none

def read64 : Stack → Option Int64
  | some lo :: some hi :: _ => some (I64.ofwords hi lo)
  | _ => none

/-- ESP changes are represented by extending/removing the prefix of the stack.
    Uninitialised and out-of-bounds accesses fail. FP arithmetic uses the
    CompCert value semantics. ST0 is a single abstract x87 return register. -/
def step (s : State) : Insn → Option State
  | .constA n => some { s with ax := n }
  | .constD n => some { s with dx := n }
  | .loadA n => do return { s with ax := ← read32 (s.stack.drop n) }
  | .loadD n => do return { s with dx := ← read32 (s.stack.drop n) }
  | .loadS n => do
    let x ← read32 (s.stack.drop n)
    return { s with xmm0 := .Vsingle (Float32'.of_bits x) }
  | .loadF n => do
    let x ← read64 (s.stack.drop n)
    return { s with xmm0 := .Vfloat (Float.of_bits x) }
  | .storeA =>
    match s.stack with
    | _ :: xs => some { s with stack := some s.ax :: xs }
    | _ => none
  | .storeD =>
    match s.stack with
    | x :: _ :: xs => some { s with stack := x :: some s.dx :: xs }
    | _ => none
  | .storeS =>
    match s.stack, s.xmm0 with
    | _ :: xs, .Vsingle x => some { s with stack := some (Float32'.to_bits x) :: xs }
    | _, _ => none
  | .storeF =>
    match s.stack, s.xmm0 with
    | _ :: _ :: xs, .Vfloat x =>
      let b := Float.to_bits x
      some { s with stack := some (I64.loword b) :: some (I64.hiword b) :: xs }
    | _, _ => none
  | .loadC => do return { s with cx := ← read32 s.stack }
  | .reloadS => do
    let x ← read32 s.stack
    return { s with xmm1 := .Vsingle (Float32'.of_bits x) }
  | .reloadF => do
    let x ← read64 s.stack
    return { s with xmm1 := .Vfloat (Float.of_bits x) }
  | .flds => do
    let x ← read32 s.stack
    return { s with st0 := .Vsingle (Float32'.of_bits x) }
  | .fldl => do
    let x ← read64 s.stack
    return { s with st0 := .Vfloat (Float.of_bits x) }
  | .sub8 => some { s with stack := none :: none :: s.stack, comparison := none, carry := none }
  | .add8 =>
    match s.stack with
    | _ :: _ :: xs => some { s with stack := xs, comparison := none, carry := none }
    | _ => none
  | .loadHighC => do return { s with cx := ← read32 (s.stack.drop 1) }
  | .adcD => do return { s with dx := I32.add (I32.add s.dx s.cx) (← s.carry), comparison := none, carry := none }
  | .sbbD => do return { s with dx := I32.sub (I32.sub s.dx s.cx) (← s.carry), comparison := none, carry := none }
  | .andD => some { s with dx := I32.and s.dx s.cx, comparison := none, carry := none }
  | .orD => some { s with dx := I32.or s.dx s.cx, comparison := none, carry := none }
  | .xorD => some { s with dx := I32.xor s.dx s.cx, comparison := none, carry := none }
  | .cmpl => some { s with carry := none, comparison := some (intFlags s.ax s.cx) }
  | .comiss =>
    some { s with carry := none, comparison := some (Asm.compare_floats32 s.xmm0 s.xmm1 (fun _ => .Vundef)) }
  | .comisd =>
    some { s with carry := none, comparison := some (Asm.compare_floats s.xmm0 s.xmm1 (fun _ => .Vundef)) }
  | .comissRev =>
    some { s with carry := none, comparison := some (Asm.compare_floats32 s.xmm1 s.xmm0 (fun _ => .Vundef)) }
  | .comisdRev =>
    some { s with carry := none, comparison := some (Asm.compare_floats s.xmm1 s.xmm0 (fun _ => .Vundef)) }
  | .setcc c => do
    let b ← Asm.eval_testcond c (← s.comparison)
    return { s with ax := flag b }
  | .setccC c => do
    let b ← Asm.eval_testcond c (← s.comparison)
    return { s with cx := flag b }
  | .imulD => some { s with dx := I32.mul s.dx s.cx, comparison := none, carry := none }
  | .imulC => some { s with cx := I32.mul s.cx s.ax, comparison := none, carry := none }
  | .addD => some { s with dx := I32.add s.dx s.cx, comparison := none, carry := some (I32.add_carry s.dx s.cx I32.zero) }
  | .mulAC => some { s with ax := I32.mul s.ax s.cx, dx := I32.mulhu s.ax s.cx, comparison := none, carry := none }
  | .negA => some { s with ax := I32.neg s.ax, comparison := none, carry := some (I32.sub_borrow I32.zero s.ax I32.zero) }
  | .adcZeroD => do return { s with dx := I32.add s.dx (← s.carry), comparison := none, carry := none }
  | .negD => some { s with dx := I32.neg s.dx, comparison := none, carry := some (I32.sub_borrow I32.zero s.dx I32.zero) }
  | .notA => some { s with ax := I32.not s.ax }
  | .notD => some { s with dx := I32.not s.dx }
  | .cltd => some { s with dx := I32.shr s.ax (I32.repr 31) }
  | .movzbl => some { s with ax := I32.zero_ext 8 s.ax }
  | .movsbl => some { s with ax := I32.sign_ext 8 s.ax }
  | .movzwl => some { s with ax := I32.zero_ext 16 s.ax }
  | .movswl => some { s with ax := I32.sign_ext 16 s.ax }
  | .cvtsd2ss => some { s with xmm0 := Val.singleoffloat s.xmm0 }
  | .cvtss2sd => some { s with xmm0 := Val.floatofsingle s.xmm0 }
  | .cvtsi2sd => some { s with xmm0 := .Vfloat (Float.of_int s.ax) }
  | .cvtsi2ss => some { s with xmm0 := .Vsingle (Float32'.of_int s.ax) }
  | .arith op => some (op.eval s)

def exec : Code → State → Option State
  | [], s => some s
  | i :: c, s => (step s i).bind (exec c)

theorem exec_append (a b : Code) (s s' : State) (h : exec a s = some s') :
    exec (a ++ b) s = exec b s' := by
  induction a generalizing s with
  | nil => simp [exec] at h; subst s; rfl
  | cons i a ih =>
    simp only [List.cons_append, exec] at *
    cases hs : step s i <;> simp [hs] at h ⊢
    exact ih _ h

structure Function where
  signature : Signature
  body : Code
  deriving Repr

def Function.asm (f : Function) : Asm.Function :=
  ⟨f.signature, f.body.map Insn.asm ++ [.Pret]⟩

def Function.run (f : Function) (s : State) : Option (Int32 × State) := do
  let s' ← exec f.body s
  match s'.stack with
  | some ra :: xs => return (ra, { s' with stack := xs })
  | _ => none

/-- Intermediate accumulator invariant. -/
def holds (s : State) : Scalar → Prop
  | .int x => s.ax = x
  | .long x => s.ax = I64.loword x ∧ s.dx = I64.hiword x
  | .single x => s.xmm0 = .Vsingle x
  | .double x => s.xmm0 = .Vfloat x

/-- ABI result invariant, after the transfer from XMM0 to ST0. -/
def returned (s : State) : Scalar → Prop
  | .int x => s.ax = x
  | .long x => I64.ofwords s.dx s.ax = x
  | .single x => s.st0 = .Vsingle x
  | .double x => s.st0 = .Vfloat x

end LCC.X86_32
