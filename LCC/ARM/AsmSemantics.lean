/- Operational semantics of ARM pre-expansion assembly, following arm/Asm.v.
   External calls are an explicit relation on the ARM symbol environment,
   arguments, traces, result and memory. -/
import LCC.ARM.AsmEval
import LCC.ARM.Globalenvs

namespace LCC.ARM

inductive Eventval : Type where
  | EVint (i : Int32)
  | EVlong (i : Int64)
  | EVfloat (f : Float)
  | EVsingle (f : Float32')
  | EVptr_global (id : Ident) (ofs : Ptrofs)
  deriving DecidableEq, Repr

/-- `Events.event`. -/
inductive Event : Type where
  | Event_syscall (name : String) (args : List Eventval) (result : Eventval)
  | Event_vload (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (result : Eventval)
  | Event_vstore (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (value : Eventval)
  | Event_annot (text : String) (args : List Eventval)
  deriving DecidableEq, Repr

/-- `Events.trace`. -/
abbrev Trace := List Event

structure Senv where
  symbols : Symbols
  pub : List Ident
  volatile : Block → Bool

def Genv.toSenv {F : Type} (ge : Genv F) : Senv := ⟨ge.symbols, ge.pub, ge.block_is_volatile⟩

abbrev ExternalCall := ExternalFunction → Senv → List Val → Mem → Trace → Val → Mem → Prop

namespace Asm

open Preg Ireg

structure State where
  rs : Regset
  m : Mem

def find_instr (ofs : Ptrofs) (c : Code) := c[ofs.toNat]?

def label_pos (l : Pos) : Nat → Code → Option Nat
  | _, [] => none
  | pos, .Plabel l' :: c => if l = l' then some (pos + 1) else label_pos l (pos + 1) c
  | pos, _ :: c => label_pos l (pos + 1) c

def goto_label (f : Function) (l : Pos) (rs : Regset) (m : Mem) : Option State := do
  let pos ← label_pos l 0 f.fn_code
  let .Vptr b _ := rs PC | none
  return ⟨set rs PC (.Vptr b (I32.repr pos)), m⟩

def exec_load (cfg : Config) (c : MemoryChunk) (addr : Val) (r : Preg)
    (rs : Regset) (m : Mem) : Option State := do
  let v ← Memory.loadv cfg c m addr
  return ⟨nextinstr (set rs r v), m⟩

def exec_store (cfg : Config) (c : MemoryChunk) (addr : Val) (r : Preg)
    (rs : Regset) (m : Mem) : Option State := do
  let m' ← Memory.storev cfg c m addr (rs r)
  return ⟨nextinstr rs, m'⟩

def exec_misc (cfg : Config) (ge : Symbols) (f : Function) (i : Instruction)
    (rs : Regset) (m : Mem) : Option State :=
  let integer := fun b so => Val.add (rs (IR b)) (eval_shift_op so rs)
  let floating := fun b n => Val.add (rs (IR b)) (Vint n)
  match i with
  | .Pb l => goto_label f l rs m
  | .Pbc c l => do
    if ← eval_testcond c rs then goto_label f l rs m else return ⟨nextinstr rs, m⟩
  | .Pbsymb id _ => some ⟨set rs PC (symbol_address ge id 0), m⟩
  | .Pbreg r _ => some ⟨set rs PC (rs (IR r)), m⟩
  | .Pblsymb id _ => some ⟨set (set rs (IR IR14) (Val.add (rs PC) Vone)) PC (symbol_address ge id 0), m⟩
  | .Pblreg r _ => some ⟨set (set rs (IR IR14) (Val.add (rs PC) Vone)) PC (rs (IR r)), m⟩
  | .Pldr r b s => exec_load cfg .Mint32 (integer b s) (IR r) rs m
  | .Pldr_a r b s => exec_load cfg .Many32 (integer b s) (IR r) rs m
  | .Pldrb r b s => exec_load cfg .Mint8unsigned (integer b s) (IR r) rs m
  | .Pldrh r b s => exec_load cfg .Mint16unsigned (integer b s) (IR r) rs m
  | .Pldrsb r b s => exec_load cfg .Mint8signed (integer b s) (IR r) rs m
  | .Pldrsh r b s => exec_load cfg .Mint16signed (integer b s) (IR r) rs m
  | .Pstr r b s => exec_store cfg .Mint32 (integer b s) (IR r) rs m
  | .Pstr_a r b s => exec_store cfg .Many32 (integer b s) (IR r) rs m
  | .Pstrb r b s => exec_store cfg .Mint8unsigned (integer b s) (IR r) rs m
  | .Pstrh r b s => exec_store cfg .Mint16unsigned (integer b s) (IR r) rs m
  | .Pfldd r b n => exec_load cfg .Mfloat64 (floating b n) (FR r) rs m
  | .Pfldd_a r b n => exec_load cfg .Many64 (floating b n) (FR r) rs m
  | .Pflds r b n => exec_load cfg .Mfloat32 (floating b n) (FR r) rs m
  | .Pfstd r b n => exec_store cfg .Mfloat64 (floating b n) (FR r) rs m
  | .Pfstd_a r b n => exec_store cfg .Many64 (floating b n) (FR r) rs m
  | .Pfsts r b n => exec_store cfg .Mfloat32 (floating b n) (FR r) rs m
  | .Pallocframe sz pos => do
    let (m1, b) := Mem.alloc m 0 sz
    let sp := Vptr b 0
    let m2 ← Memory.storev cfg .Mint32 m1 (Val.offset_ptr sp pos) (rs (IR IR13))
    return ⟨nextinstr (set (set rs (IR IR12) (rs (IR IR13))) (IR IR13) sp), m2⟩
  | .Pfreeframe sz pos => do
    let v ← Memory.loadv cfg .Mint32 m (Val.offset_ptr (rs (IR IR13)) pos)
    let .Vptr b _ := rs (IR IR13) | none
    let m' ← Mem.free m b 0 sz
    return ⟨nextinstr (set rs (IR IR13) v), m'⟩
  | .Pbtbl r tbl => do
    let .Vint n := rs (IR r) | none
    let l ← tbl[n.toNat]?
    goto_label f l (set rs (IR IR14) Vundef) m
  | _ => none

def exec_instr (cfg : Config) (ge : Symbols) (f : Function) (i : Instruction)
    (rs : Regset) (m : Mem) : Option State :=
  match exec_data cfg ge (Mem.valid_pointer m) i rs with
  | some rs' => some ⟨rs', m⟩
  | none => exec_misc cfg ge f i rs m

def undef_caller_save_regs (rs : Regset) : Regset := fun r =>
  if r = IR IR13 ∨ r ∈ (all_mregs.filter is_callee_save).map preg_of then rs r else Vundef

def extcall_arg (cfg : Config) (rs : Regset) (m : Mem) : Loc → Option Val
  | .R r => some (rs (preg_of r))
  | .S .Outgoing ofs ty =>
    Memory.loadv cfg (chunk_of_type ty) m
      (Val.offset_ptr (rs (IR IR13)) (I32.repr (fe_ofs_arg + 4 * ofs)))
  | _ => none

def extcall_arg_pair (cfg : Config) (rs : Regset) (m : Mem) : Rpair Loc → Option Val
  | .One l => extcall_arg cfg rs m l
  | .Twolong hi lo => do
    return Val.longofwords (← extcall_arg cfg rs m hi) (← extcall_arg cfg rs m lo)

def extcall_arguments (cfg : Config) (rs : Regset) (m : Mem) (sg : Signature) :=
  (loc_arguments cfg sg).mapM (extcall_arg_pair cfg rs m)

def loc_external_result (cfg : Config) (sg : Signature) := map_rpair preg_of (loc_result cfg sg)

def fetch (ge : Genv Fundef) (rs : Regset) : Option (Function × Instruction) := do
  let .Vptr b ofs := rs PC | none
  let some (.Internal f) := ge.find_funct_ptr b | none
  return (f, ← find_instr ofs f.fn_code)

def internal_step (cfg : Config) (ge : Genv Fundef) (s : State) : Option State := do
  let (f, i) ← fetch ge s.rs
  exec_instr cfg ge.symbols f i s.rs s.m

inductive Step (cfg : Config) (ge : Genv Fundef) (external : ExternalCall) :
    State → Trace → State → Prop where
  | internal {s s'} (h : internal_step cfg ge s = some s') : Step cfg ge external s [] s'
  | builtin {rs m f ef args res vs t v m'}
      (h : fetch ge rs = some (f, .Pbuiltin ef args res))
      (ha : args.mapM (eval_builtin_arg cfg ge.symbols rs (rs (IR IR13)) m) = some vs)
      (he : external ef ge.toSenv vs m t v m') :
      Step cfg ge external ⟨rs, m⟩ t
        ⟨nextinstr (set_res res v (undef_regs (IR IR14 :: (destroyed_by_builtin ef).map preg_of) rs)), m'⟩
  | external_fn {rs m b ef vs t v m'}
      (hpc : rs PC = Vptr b 0) (hf : ge.find_funct_ptr b = some (.External ef))
      (ha : extcall_arguments cfg rs m (ef_sig ef) = some vs)
      (he : external ef ge.toSenv vs m t v m') :
      Step cfg ge external ⟨rs, m⟩ t
        ⟨set (set_pair (loc_external_result cfg (ef_sig ef)) v (undef_caller_save_regs rs))
          PC (rs (IR IR14)), m'⟩

def initial_state (cfg : Config) (p : Program) : Option State := do
  let m ← Genv.init_mem cfg p
  let rs : Regset := fun _ => Vundef
  let rs := set rs PC (symbol_address (Genv.globalenv p).symbols p.prog_main 0)
  return ⟨set (set rs (IR IR14) Vzero) (IR IR13) Vzero, m⟩

def final_state (s : State) : Option Int32 :=
  match s.rs PC, s.rs (IR IR0) with
  | .Vint n, .Vint r => if n = 0 then some r else none
  | _, _ => none

inductive Silent (cfg : Config) (ge : Genv Fundef) (ext : ExternalCall) : State → State → Prop where
  | refl (s) : Silent cfg ge ext s s
  | cons {s m t} (h : Step cfg ge ext s [] m) (hs : Silent cfg ge ext m t) : Silent cfg ge ext s t

/-- Finite interpreter for *internal* execution. None represents a fuel
    limit, a stuck state, or an external or builtin call. -/
def run (cfg : Config) (ge : Genv Fundef) : Nat → State → Option Int32
  | 0, s => final_state s
  | n+1, s =>
    match final_state s with
    | some r => some r
    | none => (internal_step cfg ge s).bind (run cfg ge n)

theorem run_sound {cfg : Config} {ge : Genv Fundef} {n : Nat} {s : State} {r : Int32}
    (h : run cfg ge n s = some r) (ext : ExternalCall) :
    ∃ t, Silent cfg ge ext s t ∧ final_state t = some r := by
  induction n generalizing s with
  | zero => exact ⟨s, .refl s, h⟩
  | succ n ih =>
    rw [run] at h
    split at h
    next e => exact ⟨s, .refl s, e.trans h⟩
    next =>
      obtain ⟨m, hm, hrest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t, ht, hr⟩ := ih hrest
      exact ⟨t, .cons (.internal hm) ht, hr⟩

end Asm
end LCC.ARM
