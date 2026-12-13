/-
  EABI integer stores through R3 with value in R4. The generated leaf
  returns the untruncated input word. Only the memory write is narrowed.
-/
import LCC.PowerPC.Loadsproof

namespace LCC.PowerPC.Stores

open Encoding
open Loads (Regs Kind effective write chunk address select)

inductive Instruction where
  | Pstb (d : Int16)
  | Psth (d : Int16)
  | Pstw (d : Int16)
  | Pmr
  deriving DecidableEq, Repr

def lower (d : Int16) : Kind → Instruction
  | .s8 | .u8 => .Pstb d
  | .s16 | .u16 => .Psth d
  | .word => .Pstw d

def encode : Instruction → Int32
  | .Pstb d => dform 38 4 3 d
  | .Psth d => dform 44 4 3 d
  | .Pstw d => dform 36 4 3 d
  | .Pmr => Encoding.encode (Asm.mr 3 4)

def decode (n : Int32) : Option Instruction :=
  let (op, tail) := fields 6 26 n
  let (src, tail) := fields 5 21 tail
  let (base, d) := fields 5 16 tail
  if src = 4 ∧ base = 3 then
    match op.toNat with
    | 38 => some (.Pstb d)
    | 44 => some (.Psth d)
    | 36 => some (.Pstw d)
    | 31 => if d = 0x2378 then some .Pmr else none
    | _ => none
  else none

theorem decode_encode (i : Instruction) : decode (encode i) = some i := by
  cases i <;> simp only [decode, encode, dform, fields_append] <;> rfl

abbrev State (c : Config) := Regs c × Target.Memory c.target

def store {c : Config} (s : State c) (ch : MemoryChunk) (d : Int16) : Option (State c) :=
  (s.2.storev ch (effective (s.1 3) d) (s.1 4)).map fun m => (s.1,m)

def exec {c : Config} (s : State c) : Instruction → Option (State c)
  | .Pstb d => store s .Mint8unsigned d
  | .Psth d => store s .Mint16unsigned d
  | .Pstw d => store s .Mint32 d
  | .Pmr => some (write s.1 (s.1 4),s.2)

def emit (k : Kind) (d : Int16) : List Byte :=
  ([lower d k, .Pmr].map encode ++ [blr]).flatMap bytes

def runBytes (c : Config) (image : List Byte) (s : State c) : Option (State c) :=
  (parseWith decode image).bind (fun code => code.foldlM exec s)

theorem runBytes_emit (c : Config) (rs : Regs c) (m : Target.Memory c.target)
    (k : Kind) (d : Int16) (n : Int32) (hv : rs 4 = .int n) :
    runBytes c (emit k d) (rs,m) =
      (m.storev (chunk k) (effective (rs 3) d) (.int n)).map fun m' => (write rs (.int n),m') := by
  unfold runBytes emit
  rw [parseWith_emit decode encode _ rfl (fun i _ => decode_encode i)]
  have hs (ch : MemoryChunk) :
      ((m.storev ch (effective (rs 3) d) (.int n)).map fun m' => (rs,m')).bind
        (fun init => some (write init.1 (init.1 4),init.2)) =
        (m.storev ch (effective (rs 3) d) (.int n)).map fun m' => (write rs (.int n),m') := by
    cases m.storev ch (effective (rs 3) d) (.int n) <;> simp only [Option.map_none,
      Option.map_some, Option.bind_none, Option.bind_some, hv]
  cases k <;> simp only [chunk, lower, List.foldlM_cons, List.foldlM_nil, exec,
    store, hv, bind, pure, Option.bind_some, hs]
  all_goals cases effective (rs 3) d <;> rfl

def sig : Signature := ⟨[.Xptr,.Xint], .Xint, cc_default⟩

theorem abi (c : Config) :
    loc_arguments c sig = [.One (.R .R3),.One (.R .R4)] ∧ loc_result sig = .One .R3 :=
  ⟨rfl,rfl⟩

def inspect (f : Cminor.Function) : Option (Kind × Int16) :=
  if f.fn_sig = sig ∧ f.fn_vars = [] ∧ f.fn_stackspace = 0 then
    match f.fn_params, f.fn_body with
    | [x,y], .Sseq (.Sstore ch a (.Evar id)) (.Sreturn (some (.Evar id'))) =>
      if x ≠ y ∧ id = y ∧ id' = y then do
        let k ← select ch
        let d ← address x a
        return (k,d)
      else none
    | _, _ => none
  else none

def compile (f : Cminor.Function) : Option (List Byte) :=
  (inspect f).map fun p => emit p.1 p.2

end LCC.PowerPC.Stores
