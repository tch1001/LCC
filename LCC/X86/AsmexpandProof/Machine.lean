/-
  An executable closed-program semantics for expanded x86-64 ELF assembly.
  Memory, values, flags and ordinary instructions use LCC's Asm model. PCs
  are instruction indices. Calls push return addresses into a bounded stack
  block, and returns load and pop them. This layer precedes text and encoding.
-/
import LCC.X86.AsmexpandProof.StringMoves

namespace LCC.AsmexpandProof

open Asm

/-- Space provided by this closed-program model, including the outer return
    address. Stack accesses are checked by the ordinary memory operations. -/
def stackSize : Int := 8 * 1024 * 1024

def pushReturn (dst : Val) (rs : regset) (m : Mem) : Outcome :=
  let sp := Val.subl (rs (.IR .RSP)) (.Vlong (I64.repr 8))
  let ra := Val.offset_ptr (rs .PC) POfs.one
  match Mem.storev Mptr m sp ra with
  | none => .Stuck
  | some m' => .Next (Pregmap.set .PC dst (Pregmap.set (.IR .RSP) sp rs)) m'

def popReturn (rs : regset) (m : Mem) : Outcome :=
  let sp := rs (.IR .RSP)
  match Mem.loadv Mptr m sp with
  | none => .Stuck
  | some ra => .Next (Pregmap.set .PC ra
      (Pregmap.set (.IR .RSP) (Val.addl sp (.Vlong (I64.repr 8))) rs)) m

/-- BSWAP reverses the byte lanes of its operand. The 16-bit form uses
    ROLW by eight, which leaves the upper half of the integer unchanged. -/
def swap16 : Val → Val
  | .Vint x => .Vint (I32.or (I32.and x (I32.repr 0xffff0000))
      (I32.repr (int_of_bytes (bytes_of_int 2 (I32.unsigned x)).reverse)))
  | _ => .Vundef

def swap32 : Val → Val
  | .Vint x => .Vint (I32.repr (int_of_bytes (bytes_of_int 4 (I32.unsigned x)).reverse))
  | _ => .Vundef

def swap64 : Val → Val
  | .Vlong x => .Vlong (I64.repr (int_of_bytes (bytes_of_int 8 (I64.unsigned x)).reverse))
  | _ => .Vundef

def sqrt64 : Val → Val
  | .Vfloat x => .Vfloat (Float.sqrt x)
  | _ => .Vundef

/-- Small steps for expanded code. Source frame instructions and uninterpreted
    builtins cannot run. CFI and labels occupy an instruction index but have
    no data effects. Other expansion-only opcodes default to Asm's Stuck. -/
def exec (ge : genv) (f : Asm.Function) (i : Instruction) (rs : regset)
    (m : Mem) : Outcome :=
  match i with
  | .Pallocframe .. | .Pfreeframe .. | .Pbuiltin .. => .Stuck
  | .Pcall_s id _ => pushReturn (Genv.symbol_address ge id POfs.zero) rs m
  | .Pcall_r r _ => pushReturn (rs (.IR r)) rs m
  | .Pret => popReturn rs m
  | .Pcfi_adjust _ | .Pnop => .Next (nextinstr rs) m
  | .Pbswap16 r =>
    .Next (nextinstr_nf (Pregmap.set (.IR r) (swap16 (rs (.IR r))) rs)) m
  | .Pbswap32 r =>
    .Next (nextinstr (Pregmap.set (.IR r) (swap32 (rs (.IR r))) rs)) m
  | .Pbswap64 r =>
    .Next (nextinstr (Pregmap.set (.IR r) (swap64 (rs (.IR r))) rs)) m
  | .Psqrtsd dst src =>
    .Next (nextinstr (Pregmap.set (.FR dst) (sqrt64 (rs (.FR src))) rs)) m
  | .Pmovb_rm rd a => lowLoad ge rs m rd a .Mint8unsigned (I32.repr 0xffffff00)
  | .Pmovw_rm rd a => lowLoad ge rs m rd a .Mint16unsigned (I32.repr 0xffff0000)
  | .Prep_movsl => repMovsl rs m
  | .Pmovsb => stringMove rs m 1 1 false
  | .Pmovsw => stringMove rs m 2 1 false
  | .Psubq_ri rd n =>
    .Next (nextinstr_nf (Pregmap.set (.IR rd)
      (Val.subl (rs (.IR rd)) (.Vlong n)) rs)) m
  | _ => exec_instr ge f i rs m

/-- The entry convention mirrors Asm.initial_state_intro on the source.
    For the expanded machine, a fresh stack holds the null return sentinel
    at its top and RSP points to that slot, 8 modulo 16. -/
def entryRegs (p : Asm.program) (sp ra : Val) : regset :=
  Pregmap.set (.IR .RSP) sp (Pregmap.set .RA ra
    (Pregmap.set .PC
      (Genv.symbol_address (Genv.globalenv p) p.prog_main POfs.zero)
      (Pregmap.init .Vundef)))

def start (p : Asm.program) : Option Asm.State := do
  let m ← Genv.init_mem p
  let (m', b) := Mem.alloc m 0 stackSize
  let sp := Val.Vptr b (POfs.repr (stackSize - 8))
  let m'' ← Mem.storev Mptr m' sp Vnullptr
  return .State (entryRegs p sp .Vundef) m''

def sourceStart (p : Asm.program) : Option Asm.State := do
  let m ← Genv.init_mem p
  return .State (entryRegs p Vnullptr Vnullptr) m

abbrev Execute := genv → Asm.Function → Instruction → regset → Mem → Outcome

/-- Fetch an internal instruction at the actual PC. Each step uses the
    current function's code and labels. External calls fail closed. -/
def tick (execute : Execute) (ge : genv) : Asm.State → Option Asm.State
  | .State rs m =>
    match rs .PC with
    | .Vptr b ofs =>
      match Genv.find_funct_ptr ge b with
      | some (.Internal f) =>
        match find_instr (POfs.unsigned ofs) f.fn_code with
        | some i =>
          match execute ge f i rs m with
          | .Next rs' m' => some (.State rs' m')
          | .Stuck => none
        | none => none
      | _ => none
    | _ => none

def result : Asm.State → Option Int32
  | .State rs _ =>
    if rs .PC = Vnullptr then
      match rs (.IR .RAX) with
      | .Vint r => some r
      | _ => none
    else none

/-- Returning to the outer sentinel requires the top of the original stack
    block. It is the last allocated block, since target execution has no
    allocation instruction and external calls are outside this machine. -/
def exitResult : Asm.State → Option Int32
  | s@(.State rs m) =>
    match rs (.IR .RSP) with
    | .Vptr b ofs =>
      if b.succ = m.nextblock ∧ ofs = POfs.repr stackSize then result s else none
    | _ => none

def Step (ge : genv) (s : Asm.State) (t : Trace) (s' : Asm.State) : Prop :=
  t = E0 ∧ tick exec ge s = some s'

def semantics (p : Asm.program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv Step (fun s => start p = some s)
    (fun s r => exitResult s = some r) (Genv.globalenv p)

theorem sourceStart_sound {p : Asm.program} {s : Asm.State}
    (h : sourceStart p = some s) : InitialState p s := by
  cases hm : Genv.init_mem p with
  | none => simp [sourceStart, hm] at h
  | some m =>
    simp [sourceStart, hm] at h
    subst s
    exact .initial_state_intro m hm

theorem result_sound {s : Asm.State} {r : Int32}
    (h : result s = some r) : FinalState s r := by
  cases s with
  | State rs m =>
    by_cases hpc : rs .PC = Vnullptr
    · simp only [result, hpc, if_true] at h
      split at h <;> try contradiction
      cases h
      exact .final_state_intro rs m _ hpc ‹_›
    · simp [result, hpc] at h

theorem tick_internal {execute : Execute} {ge : genv} {rs : regset} {m : Mem}
    {s' : Asm.State} (h : tick execute ge (.State rs m) = some s') :
    ∃ b ofs f i rs' m', rs .PC = .Vptr b ofs ∧
      Genv.find_funct_ptr ge b = some (.Internal f) ∧
      find_instr (POfs.unsigned ofs) f.fn_code = some i ∧
      execute ge f i rs m = .Next rs' m' ∧ s' = .State rs' m' := by
  simp only [tick] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨_, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, rfl⟩

theorem sourceTick_sound [ExternalCalls] {ge : genv} {s s' : Asm.State}
    (h : tick exec_instr ge s = some s') : Asm.Step ge s E0 s' := by
  cases s
  obtain ⟨b, ofs, f, i, rs', m', hpc, hf, hi, he, rfl⟩ := tick_internal h
  exact .exec_step_internal b ofs f i _ _ rs' m' hpc hf hi he

end LCC.AsmexpandProof
