/- Execution of expanded ARM assembly.

   All frames live in one stack block of a fixed size, allocated before
   `main` starts. The pseudo-instructions for frames have no meaning here,
   and no instruction allocates or frees memory.

   Before expansion a D register holds one value, single or double. The
   physical argument convention also uses the odd-numbered S registers, so
   the state records the contents of the upper half of a D register whose
   value is not a double. Moving a word between register banks keeps its 32
   bits. Upper halves are forgotten by all instructions other than copies
   and jumps, which is less than the hardware guarantees. -/
import LCC.ARM.Asmexpand
import LCC.ARM.Evaluator
import LCC.ARM.Smallstep

namespace LCC.ARM.Expanded
open Asm Asmexpand Preg Ireg Freg

/-! ## Register banks -/

structure Regs where
  rs : Regset
  odd : Freg → Val

/-- The D register of an S register, and whether it is its upper half. -/
def bank : Sreg → Freg × Bool
  | .SR0 => (.FR0,false) | .SR1 => (.FR0,true) | .SR2 => (.FR1,false) | .SR3 => (.FR1,true)
  | .SR4 => (.FR2,false) | .SR5 => (.FR2,true) | .SR6 => (.FR3,false) | .SR7 => (.FR3,true)
  | .SR8 => (.FR4,false) | .SR9 => (.FR4,true) | .SR10 => (.FR5,false) | .SR11 => (.FR5,true)
  | .SR12 => (.FR6,false) | .SR13 => (.FR6,true) | .SR14 => (.FR7,false) | .SR15 => (.FR7,true)
  | .SR16 => (.FR8,false) | .SR17 => (.FR8,true) | .SR18 => (.FR9,false) | .SR19 => (.FR9,true)
  | .SR20 => (.FR10,false) | .SR21 => (.FR10,true) | .SR22 => (.FR11,false) | .SR23 => (.FR11,true)
  | .SR24 => (.FR12,false) | .SR25 => (.FR12,true) | .SR26 => (.FR13,false) | .SR27 => (.FR13,true)
  | .SR28 => (.FR14,false) | .SR29 => (.FR14,true) | .SR30 => (.FR15,false) | .SR31 => (.FR15,true)

/-- A word as the core registers hold it, and as the S registers hold it. -/
def core : Val → Val
  | .Vsingle s => .Vint s.to_bits
  | v => v

/-- A single register holds no part of a wider value. -/
def word : Val → Val
  | .Vfloat _ | .Vlong _ => .Vundef
  | v => v

def vfp : Val → Val
  | .Vint n => .Vsingle (Float32'.of_bits n)
  | v => word v

def lower : Val → Val
  | .Vfloat d => .Vsingle (Float32'.of_bits (I64.loword d.to_bits))
  | v => word v

def upper (v high : Val) : Val :=
  match v with
  | .Vfloat d => .Vsingle (Float32'.of_bits (I64.hiword d.to_bits))
  | _ => word high

/-- The double made of two core words. -/
def pair (lo hi : Val) : Val :=
  match lo, hi with
  | .Vint a, .Vint b => .Vfloat (Float.from_words b a)
  | _, _ => vfp lo

namespace Regs

def get (r : Regs) (s : Freg × Bool) : Val :=
  if s.2 then upper (r.rs (FR s.1)) (r.odd s.1) else lower (r.rs (FR s.1))

def setOdd (r : Regs) (f : Freg) (v : Val) : Regs :=
  { r with odd := fun g => if g = f then v else r.odd g }

def set (r : Regs) (s : Freg × Bool) (v : Val) : Regs :=
  if s.2 then ⟨Asm.set r.rs (FR s.1) (lower (r.rs (FR s.1))), (r.setOdd s.1 v).odd⟩
  else ⟨Asm.set r.rs (FR s.1) v, (r.setOdd s.1 (r.get (s.1,true))).odd⟩

/-- The copies emitted at the borders of the calling convention. -/
def move (r : Regs) : Instruction → Option Regs
  | .Pfcpyd d a => some ⟨Asm.set r.rs (FR d) (r.rs (FR a)), (r.setOdd d (r.odd a)).odd⟩
  | .Pfcpy_sf d a => some (r.set (bank d) (r.get (a,false)))
  | .Pfcpy_fs d a => some (r.set (d,false) (r.get (bank a)))
  | .Pfcpy_if d a => some ⟨Asm.set r.rs (IR d) (core (r.get (a,false))), r.odd⟩
  | .Pfcpy_fi d a => some (r.set (d,false) (vfp (r.rs (IR a))))
  | .Pfcpy_iif lo hi a =>
    some ⟨Asm.set (Asm.set r.rs (IR lo) (core (r.get (a,false)))) (IR hi) (core (r.get (a,true))), r.odd⟩
  | .Pfcpy_fii d lo hi =>
    some ⟨Asm.set r.rs (FR d) (pair (r.rs (IR lo)) (r.rs (IR hi))), (r.setOdd d (vfp (r.rs (IR hi)))).odd⟩
  | _ => none

/-- Forget the upper halves. -/
def of (rs : Regset) : Regs := ⟨rs, fun _ => .Vundef⟩

end Regs

/-- The effect of a sequence of copies, as at the border of a function that
    is not part of the program. -/
def moves (code : Code) (r : Regs) : Regs := code.foldl (fun r i => (r.move i).getD r) r

/-! ## Instructions -/

structure State where
  regs : Regs
  m : Mem

def byteswap (n : Int32) : Int32 := I32.repr (decode_int (encode_int 4 (I32.unsigned n)).reverse)

/-- Swap the two bytes of each halfword. -/
def halfswap (n : Int32) : Int32 :=
  ((n >>> 8) &&& 0x00ff00ff#32) ||| ((n &&& 0x00ff00ff#32) <<< 8)

def onInt (f : Int32 → Int32) : Val → Val
  | .Vint n => .Vint (f n)
  | _ => .Vundef

/-- `subs`: the carry is the absence of a borrow. -/
def subFlags (rs : Regset) (a b : Val) : Regset := compare_int rs a b (fun _ _ => false)

/-- `a - b - 1 + carry` -/
def subCarry (a b carry : Val) : Val := Val.sub (Val.sub a b) (Val.sub Vone carry)

/-- Store the registers at increasing addresses. -/
def push (cfg : Config) (rs : Regset) : List Ireg → Val → Mem → Option Mem
  | [], _, m => some m
  | r :: regs, a, m => do
    let m ← Memory.storev cfg .Mint32 m a (rs (IR r))
    push cfg rs regs (Val.offset_ptr a 4) m

/-- Post-increment accesses. The hardware forbids `r = b`. -/
def loadPost (cfg : Config) (c : MemoryChunk) (r b : Ireg) (s : ShiftOp) (rs : Regset) (m : Mem) :
    Option Asm.State := do
  if r = b then none
  let v ← Memory.loadv cfg c m (rs (IR b))
  return ⟨nextinstr (set (set rs (IR r) v) (IR b) (Val.add (rs (IR b)) (eval_shift_op s rs))), m⟩

def storePost (cfg : Config) (c : MemoryChunk) (r b : Ireg) (s : ShiftOp) (rs : Regset) (m : Mem) :
    Option Asm.State := do
  if r = b then none
  let m' ← Memory.storev cfg c m (rs (IR b)) (rs (IR r))
  return ⟨nextinstr (set rs (IR b) (Val.add (rs (IR b)) (eval_shift_op s rs))), m'⟩

/-- The alignment that an access to `w` bytes needs. VFP accesses need words. -/
def copyAlign (w : Nat) : Int := if w = 8 then 4 else w

/-- Copy `w` bytes. A register holds any bytes, but the values of this
    model describe only words that are defined as a whole. A load and a store
    through a scratch register are therefore one instruction here. -/
def copyBytes (w : Nat) (dst src : Val) (m : Mem) : Option Mem :=
  match dst, src with
  | .Vptr bd od, .Vptr bs os =>
    if w ∈ [1,2,4,8] ∧ (copyAlign w ∣ I32.unsigned od ∧ I32.unsigned od + w ≤ I32.modulus) ∧
        copyAlign w ∣ I32.unsigned os ∧ I32.unsigned os + w ≤ I32.modulus then
      (Mem.loadbytes m bs (I32.unsigned os) w).bind (Mem.storebytes m bd (I32.unsigned od))
    else none
  | _, _ => none

def copyScratch (w : Nat) : Preg := if w = 8 then FR FR7 else IR IR14

def copyFixed (w : Nat) (s : Ireg) (a : Int32) (d : Ireg) (b : Int32) (rs : Regset) (m : Mem) :
    Option Asm.State :=
  if d = IR14 then none else
    (copyBytes w (Val.add (rs (IR d)) (.Vint b)) (Val.add (rs (IR s)) (.Vint a)) m).map fun m' =>
      ⟨nextinstr (set rs (copyScratch w) .Vundef), m'⟩

/-- The load, the decrement of the counter `IR14`, and the store. -/
def copyPost (w : Nat) (s d : Ireg) (rs : Regset) (m : Mem) : Option Asm.State :=
  if s = d ∨ s ∈ [IR12,IR14] ∨ d ∈ [IR12,IR14] then none else
    (copyBytes w (rs (IR d)) (rs (IR s)) m).map fun m' =>
      ⟨nextinstr (set (set (set (set (subFlags rs (rs (IR IR14)) (.Vint 1)) (IR IR14)
        (Val.sub (rs (IR IR14)) (.Vint 1))) (IR IR12) .Vundef)
        (IR s) (Val.add (rs (IR s)) (.Vint (I32.repr w)))) (IR d) (Val.add (rs (IR d)) (.Vint (I32.repr w)))), m'⟩

/-- Instructions that only expansion introduces, except for the copies of the
    calling convention. -/
def exec_expanded (cfg : Config) (f : Function) (i : Instruction) (rs : Regset) (m : Mem) :
    Option Asm.State :=
  let wr := fun r v => some ⟨nextinstr (set rs (IR r) v), m⟩
  match i with
  | .Pcfi_adjust _ | .Pnop | .Pdmb | .Pdsb | .Pisb => some ⟨nextinstr rs, m⟩
  | .Ppush regs => do
    let sp := Val.offset_ptr (rs (IR IR13)) (I32.repr (-4 * regs.length))
    let m' ← push cfg rs regs sp m
    return ⟨nextinstr (set rs (IR IR13) sp), m'⟩
  | .Pbne l => do
    if ← eval_testcond .TCne rs then goto_label f l rs m else return ⟨nextinstr rs, m⟩
  | .Padds r a s =>
    let b := eval_shift_op s rs
    some ⟨nextinstr (set (addFlags rs (rs (IR a)) b) (IR r) (Val.add (rs (IR a)) b)), m⟩
  | .Psubs r a s =>
    let b := eval_shift_op s rs
    some ⟨nextinstr (set (subFlags rs (rs (IR a)) b) (IR r) (Val.sub (rs (IR a)) b)), m⟩
  | .Prsbs r a s =>
    let b := eval_shift_op s rs
    some ⟨nextinstr (set (subFlags rs b (rs (IR a))) (IR r) (Val.sub b (rs (IR a)))), m⟩
  | .Padc r a s => wr r (Val.add (Val.add (rs (IR a)) (eval_shift_op s rs)) (rs (CR .CC)))
  | .Psbc r a s => wr r (subCarry (rs (IR a)) (eval_shift_op s rs) (rs (CR .CC)))
  -- Thumb-2 has two instructions instead, and the first sets flags.
  | .Prsc r a s => some ⟨nextinstr_nf (set rs (IR r) (subCarry (eval_shift_op s rs) (rs (IR a)) (rs (CR .CC)))), m⟩
  | .Pclz r a => wr r (onInt (fun n => BitVec.clz n) (rs (IR a)))
  | .Prev r a => wr r (onInt byteswap (rs (IR a)))
  | .Prev16 r a => wr r (onInt halfswap (rs (IR a)))
  | .Pfsqrt r a => some ⟨nextinstr (set rs (FR r) (match rs (FR a) with
      | .Vfloat x => .Vfloat (Target.fp64.sqrt cfg.target x)
      | _ => .Vundef)), m⟩
  | .Pldr_p r b s => loadPost cfg .Mint32 r b s rs m
  | .Pldrb_p r b s => loadPost cfg .Mint8unsigned r b s rs m
  | .Pldrh_p r b s => loadPost cfg .Mint16unsigned r b s rs m
  | .Pstr_p r b s => storePost cfg .Mint32 r b s rs m
  | .Pstrb_p r b s => storePost cfg .Mint8unsigned r b s rs m
  | .Pstrh_p r b s => storePost cfg .Mint16unsigned r b s rs m
  | .Pcopy w s a d b => copyFixed w s a d b rs m
  | .Pcopy_p w s d => copyPost w s d rs m
  | _ => none

/-- Jumps and calls leave the physical argument registers alone. -/
def jumps : Instruction → Bool
  | .Pb _ | .Pbsymb .. | .Pbreg .. | .Pblsymb .. | .Pblreg .. | .Plabel _ | .Pcfi_adjust _ => true
  | _ => false

def frames : Instruction → Bool
  | .Pallocframe .. | .Pfreeframe .. => true
  | _ => false

def exec (cfg : Config) (ge : Symbols) (f : Function) (i : Instruction) (s : State) : Option State :=
  match s.regs.move i with
  | some r => some ⟨⟨nextinstr r.rs, r.odd⟩, s.m⟩
  | none => do
    if frames i then none
    let t ← (exec_expanded cfg f i s.regs.rs s.m).orElse fun _ => exec_instr cfg ge f i s.regs.rs s.m
    return ⟨if jumps i then ⟨t.rs, s.regs.odd⟩ else .of t.rs, t.m⟩

/-! ## Programs -/

/-- Builtins that expansion leaves in the code. They stand for text that the
    printer emits, and their events come from the external semantics. A
    volatile access has the address in a register and stands for the loads
    or stores of `Inline.render`. The flags are lost. -/
def kept : ExternalFunction → Bool
  | .EF_annot .. | .EF_debug .. | .EF_inline_asm .. | .EF_vload _ | .EF_vstore _ => true
  | .EF_builtin name _ => external name
  | _ => false

def calls : Instruction → Bool
  | .Pblsymb .. | .Pblreg .. => true
  | _ => false

/-- The program counter is the position of an instruction. Return addresses are
    data, so a program can compute with them, and for a processor they are
    addresses. An instance says which offset in the code of a function a call
    saves, and which position such an offset has. The default is the position
    itself, as in CompCert. -/
class Offsets where
  saved : Code → Nat → Int32
  found : Code → Int32 → Int32
  found_zero : ∀ c, found c 0 = 0
  found_saved : ∀ {c : Code} {n : Nat} {i : Instruction}, c[n]? = some i → calls i = true →
    (c.length : Int) ≤ I32.max_unsigned → found c (saved c (n+1)) = I32.repr ((n+1 : Nat) : Int)

instance (priority := low) positions : Offsets where
  saved _ n := I32.repr n
  found _ o := o
  found_zero _ := rfl
  found_saved _ _ _ := rfl

variable [Offsets] [Caller]

/-- The program counter after a jump to an address. -/
def arrive (ge : Genv Asm.Fundef) : Val → Val
  | .Vptr b o =>
    match ge.find_funct_ptr b with
    | some (.Internal f) => .Vptr b (Offsets.found f.fn_code o)
    | _ => .Vptr b o
  | v => v

/-- The address that a call at `pc` saves. -/
def linkAddress (f : Function) : Val → Val
  | .Vptr b n => .Vptr b (Offsets.saved f.fn_code (n.toNat+1))
  | _ => .Vundef

/-- Jumps to addresses, and calls, with these offsets. -/
def linked (ge : Genv Asm.Fundef) (f : Function) (i : Instruction) (s t : State) : State :=
  let jump := fun rs : Regset => ({ t with regs := ⟨set rs PC (arrive ge (rs PC)), t.regs.odd⟩ } : State)
  match i with
  | .Pbreg .. => jump t.regs.rs
  | .Pblsymb .. | .Pblreg .. => jump (set t.regs.rs (IR IR14) (linkAddress f (s.regs.rs PC)))
  | _ => t

def advance (cfg : Config) (ge : Genv Asm.Fundef) (s : State) : Option State := do
  let (f, i) ← fetch ge s.regs.rs
  (exec cfg ge.symbols f i s).map (linked ge f i s)

inductive Step (cfg : Config) (ge : Genv Asm.Fundef) (ext : ExternalCall) :
    State → Trace → State → Prop where
  | internal {s s'} (h : advance cfg ge s = some s') : Step cfg ge ext s [] s'
  | builtin {r m f ef args res vs t v m'}
      (h : fetch ge r.rs = some (f, .Pbuiltin ef args res)) (hk : kept ef = true)
      (ha : args.mapM (eval_builtin_arg cfg ge.symbols r.rs (r.rs (IR IR13)) m) = some vs)
      (he : ext ef ge.toSenv vs m t v m') :
      Step cfg ge ext ⟨r, m⟩ t
        ⟨.of (nextinstr_nf (set_res res v
          (undef_regs (IR IR14 :: (destroyed_by_builtin ef).map preg_of) r.rs))), m'⟩
  /-- An external function follows the physical convention: it finds single
      and double arguments where the caller moved them. -/
  | external {r r' m b ef vs t v m'}
      (hpc : r.rs PC = .Vptr b 0) (hf : ge.find_funct_ptr b = some (.External ef))
      (hr : r' = moves (fixup_arguments cfg .incoming (ef_sig ef)) r)
      (ha : extcall_arguments cfg r'.rs m (ef_sig ef) = some vs)
      (he : ext ef ge.toSenv vs m t v m') :
      Step cfg ge ext ⟨r, m⟩ t
        ⟨moves (fixup_result cfg .outgoing (ef_sig ef))
          (.of (set (set_pair (loc_external_result cfg (ef_sig ef)) v (undef_caller_save_regs r'.rs))
            PC (arrive ge (r.rs (IR IR14))))), m'⟩

/-- `size` bytes of stack, with the stack pointer at its upper end. -/
def start [Caller] (cfg : Config) (size : Int) (p : Asm.Program) : Option State := do
  let m ← Genv.init_mem cfg p
  let (m, stk) := Mem.alloc m 0 size
  let rs : Regset := set (fun _ => .Vundef) PC (symbol_address (Genv.globalenv p).symbols p.prog_main 0)
  return ⟨.of (set (set rs (IR IR14) (.Vint Caller.address)) (IR IR13) (.Vptr stk (I32.repr size))), m⟩

/-- `main` has returned, with an integer in R0. -/
def result [Caller] (s : State) : Option Int32 :=
  match s.regs.rs PC, s.regs.rs (IR IR0) with
  | .Vint n, .Vint r => if n = Caller.address then some r else none
  | _, _ => none

def common_step (cfg : Config) (ext : ExternalCall) (ge : Genv Asm.Fundef)
    (s : State) (t : LCC.Trace) (s' : State) : Prop :=
  ∃ tr, Step cfg ge ext s tr s' ∧ Adapter.trace tr = t

def semantics [Caller] (cfg : Config) (ext : ExternalCall) (size : Int) (p : Asm.Program) :
    Smallstep.Semantics :=
  ⟨State, Genv Asm.Fundef, common_step cfg ext, fun s => start cfg size p = some s,
    fun s n => result s = some n, Genv.globalenv p, Adapter.symbols p⟩

def machine [Caller] (cfg : Config) (size : Int) (p : Asm.Program) : Machine State :=
  ⟨start cfg size p, result, advance cfg (Genv.globalenv p)⟩

end LCC.ARM.Expanded
