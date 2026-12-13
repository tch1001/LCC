/-
  Restricted byte decoding for the SysV va_arg and va_saveregs leaves.
  Fetch bodies have two fixed basic-block shapes. Their immediates,
  addressing displacements and transfer widths come from the linked text.
-/
import LCC.Runtime.Leaf
import LCC.Runtime.VarargCall

namespace LCC.Runtime.X86.Vararg

open Asm

private def rel8 (d : Nat) : Int := if d < 128 then d else (d : Int) - 256

/-- Form of the load and its result register. -/
inductive Transfer where
  | eax | rax | xmm0
  deriving DecidableEq

def Transfer.chunk : Transfer → MemoryChunk
  | .eax => .Mint32
  | .rax => .Mint64
  | .xmm0 => .Mfloat64

structure FetchBody where
  readField : Int
  limit : Int32
  registerBase : Int
  indexed : Transfer
  stride : Int
  writeField : Int
  stackBase : Int
  direct : Transfer
  bump : Int
  writeStack : Int
  deriving DecidableEq

private def indexedLoad : List Nat → Option (Transfer × List Nat)
  | 0x8b::0x04::0x16::t => some (.eax,t)
  | 0x48::0x8b::0x04::0x16::t => some (.rax,t)
  | 0xf2::0x0f::0x10::0x04::0x16::t => some (.xmm0,t)
  | _ => none

private def directLoad : List Nat → Option (Transfer × List Nat)
  | 0x48::0x8b::0x06::t => some (.rax,t)
  | 0xf2::0x0f::0x10::0x06::t => some (.xmm0,t)
  | _ => none

/-- Decode both branches, checking that JAE lands exactly at the start
    of the second block and that both return instructions are present. -/
def decodeFetch (text : List Nat) : Option FetchBody := do
  guard (text.all (· < 256))
  let (rd, cmp) ← match text with
    | 0x8b::0x17::t => some (0,t)
    | 0x8b::0x57::d::t => some (rel8 d,t)
    | _ => none
  let (limit, branch) ← match cmp with
    | 0x83::0xfa::x::t => some (I32.repr (rel8 x),t)
    | 0x81::0xfa::a::b::c::d::t => some (I32.repr (little a b c d),t)
    | _ => none
  let 0x73::j::body := branch | none
  let 0x48::0x8b::0x77::base::indexed := body | none
  let (reg, afterReg) ← indexedLoad indexed
  let 0x83::0xc2::stride::store := afterReg | none
  let (wr, overflow) ← match store with
    | 0x89::0x17::0xc3::t => some (0,t)
    | 0x89::0x57::d::0xc3::t => some (rel8 d,t)
    | _ => none
  guard (decide ((body.length : Int) = rel8 j + (overflow.length : Int)))
  let 0x48::0x8b::0x77::stack::direct := overflow | none
  let (mem, afterMem) ← directLoad direct
  let [0x48,0x83,0xc6,bump,0x48,0x89,0x77,wrStack,0xc3] := afterMem | none
  return ⟨rd,limit,rel8 base,reg,rel8 stride,wr,rel8 stack,mem,rel8 bump,rel8 wrStack⟩

/-- The only admitted tail jump is an actual signed rel8 jump from the
    composite symbol to the candidate int64 symbol. -/
def body (im i64 : Image) : Option FetchBody :=
  match im.text with
  | [0xeb,d] =>
    if d < 256 ∧ im.base + 2 + rel8 d = i64.base then decodeFetch i64.text else none
  | _ => decodeFetch im.text

def Kind.expected : Kind → FetchBody
  | .int32 => ⟨0,I32.repr 48,16,.eax,8,0,8,.rax,8,8⟩
  | .int64 | .composite => ⟨0,I32.repr 48,16,.rax,8,0,8,.rax,8,8⟩
  | .float64 => ⟨4,I32.repr 176,16,.xmm0,16,4,8,.xmm0,8,8⟩

def checkFetch (k : Kind) (im i64 : Image) : Bool :=
  decide (body im i64 = some k.expected)

private def Transfer.overflow (transfer : Transfer) (lowWord : Bool) (m : Mem)
    (rsi : Val) : Option Val := do
  if lowWord && transfer == .rax then
    let _ ← Mem.loadv .Mint64 m rsi
    Mem.loadv .Mint32 m rsi
  else Mem.loadv transfer.chunk m rsi

def FetchBody.exec (code : FetchBody) (lowWord : Bool) (ap : Val) (m : Mem) :
    Option (Val × Mem) := do
  let .Vint edx ← Mem.loadv .Mint32 m (plus ap code.readField) | none
  if I32.ltu edx code.limit then
    let rsi ← Mem.loadv .Mint64 m (plus ap code.registerBase)
    let v ← Mem.loadv code.indexed.chunk m (plus rsi (I32.unsigned edx))
    let edx := I32.add edx (I32.repr code.stride)
    let m' ← Mem.storev .Mint32 m (plus ap code.writeField) (.Vint edx)
    return (v,m')
  else
    let rsi ← Mem.loadv .Mint64 m (plus ap code.stackBase)
    let v ← code.direct.overflow lowWord m rsi
    let m' ← Mem.storev .Mint64 m (plus ap code.writeStack) (plus rsi code.bump)
    return (v,m')

def runFetch (k : Kind) (im i64 : Image) (ap : Val) (m : Mem) : Option (Val × Mem) := do
  let code ← body im i64
  code.exec (k == .int32) ap m

theorem runFetch_eq (k : Kind) (im i64 : Image) (ap : Val) (m : Mem)
    (hc : checkFetch k im i64 = true) : runFetch k im i64 ap m = fetch k ap m := by
  have he := of_decide_eq_true hc
  simp only [runFetch, he, Option.bind_eq_bind, Option.bind_some]
  cases k <;> simp [FetchBody.exec, fetch, Kind.expected, Kind.ty, Kind.chunk,
    Transfer.overflow, loadOverflow, Transfer.chunk, floating, chunk_of_type]
  all_goals
    apply congrArg (Option.bind _)
    funext v
    cases v <;> rfl

theorem checked_fetch_correct (k : Kind) (im i64 : Image) (hc : checkFetch k im i64 = true)
    {a : Areas} {p : Position} {m : Mem} (hp : p.Valid) (h : Cursor a p m) (v : Val)
    (ha : Argument a p k m v) :
    ∃ m', runFetch k im i64 (a.ap.ptr 0) m = some (v,m') ∧ Updated a (p.advance k.ty) m m' := by
  rw [runFetch_eq _ _ _ _ _ hc]
  exact fetch_correct hp h k v ha

/-! ### Register save area -/

private def gpStore : List Nat → Option (Slot × List Nat)
  | 0x49::0x89::0x3a::t => some (⟨0,.IR .RDI,false⟩,t)
  | 0x49::0x89::0x72::d::t => some (⟨rel8 d,.IR .RSI,false⟩,t)
  | 0x49::0x89::0x52::d::t => some (⟨rel8 d,.IR .RDX,false⟩,t)
  | 0x49::0x89::0x4a::d::t => some (⟨rel8 d,.IR .RCX,false⟩,t)
  | 0x4d::0x89::0x42::d::t => some (⟨rel8 d,.IR .R8,false⟩,t)
  | 0x4d::0x89::0x4a::d::t => some (⟨rel8 d,.IR .R9,false⟩,t)
  | _ => none

private def fpStore : List Nat → Option (Slot × List Nat)
  | 0x41::0x0f::0x29::modrm::t => do
    let (disp, rest) ← match modrm / 64, t with
      | 1,d::tail => some (rel8 d,tail)
      | 2,a::b::c::d::tail => some (I32.signed (I32.repr (little a b c d)),tail)
      | _,_ => none
    guard (modrm % 8 == 2)
    let some src := [Freg.XMM0,.XMM1,.XMM2,.XMM3,.XMM4,.XMM5,.XMM6,.XMM7][modrm / 8 % 8]?
      | none
    return (⟨disp,.FR src,true⟩,rest)
  | _ => none

private def stores (decode : List Nat → Option (Slot × List Nat)) :
    Nat → List Nat → Option (List Slot × List Nat)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (s,ys) ← decode xs
    let (ss,zs) ← stores decode n ys
    return (s::ss,zs)

/-- MOVQ stores, TESTB AL, JE, MOVAPS stores, RET. The branch target must
    coincide with the sole return position. -/
def decodeSave (text : List Nat) : Option (List Slot × List Slot) := do
  guard (text.all (· < 256))
  let (gp,header) ← stores gpStore 6 text
  let 0x84::0xc0::0x74::j::block := header | none
  let (fp,[0xc3]) ← stores fpStore 8 block | none
  guard (decide ((block.length : Int) = rel8 j + 1))
  return (gp,fp)

def checkSave (im : Image) : Bool := decide (decodeSave im.text = some (gpSlots,fpSlots))

def runSave (im : Image) (r : regset) (m : Mem) : Option Mem := do
  let (gp,fp) ← decodeSave im.text
  let .Vptr b offset := r (.IR .R10) | none
  let a : Address := ⟨b,POfs.unsigned offset⟩
  let m₁ ← saveList a r gp m
  let low ← match r (.IR .RAX) with
    | .Vint x => some (I32.unsigned x % 256)
    | .Vlong x => some (I64.unsigned x % 256)
    | _ => none
  if low == 0 then return m₁
  guard (a.off % 16 == 0)
  saveList a r fp m₁

private theorem save_append (a : Address) (r : regset) (l₁ l₂ : List Slot) (m : Mem) :
    saveList a r (l₁ ++ l₂) m = (saveList a r l₁ m).bind (saveList a r l₂) := by
  induction l₁ generalizing m with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.cons_append, saveList, Option.bind_eq_bind]
    cases s.store a r m with
    | none => rfl
    | some m' => exact ih m'

theorem runSave_eq (im : Image) (r : regset) (m : Mem)
    (hc : checkSave im = true) : runSave im r m = saveRegs r m := by
  have he := of_decide_eq_true hc
  simp only [runSave, he, Option.bind_eq_bind, Option.bind_some, saveRegs]
  cases r (.IR .R10) <;> try rfl
  rename_i b ofs
  let a := Address.mk b (POfs.unsigned ofs)
  have branch (x : Int) :
      (saveList a r gpSlots m).bind (fun m₁ =>
        if x == 0 then some m₁ else do
          guard (a.off % 16 == 0)
          saveList a r fpSlots m₁) =
      (do guard (x == 0 || a.off % 16 == 0)
          saveList a r (slots (x != 0)) m) := by
    by_cases hx : x = 0 <;> by_cases hal : a.off % 16 = 0 <;>
      simp [slots,hx,hal,save_append]
  cases r (.IR .RAX) with
  | Vint x => exact branch (I32.unsigned x % 256)
  | Vlong x => exact branch (I64.unsigned x % 256)
  | _ =>
    change (saveList a r gpSlots m).bind (fun _ => none) = (none : Option Mem)
    cases saveList a r gpSlots m <;> rfl

/-- First variadic retrieval with candidate bytes at both runtime sites.
    As in first_fetch, the RSP/RDX values at va_start are supplied by the
    caller of this local composition theorem. -/
theorem checked_first_fetch (ge : Asm.genv) (s : Asmexpandaux.Emitter)
    (m : Mem) (r rs : regset) (ap sp : Address) (a : Areas) (p : Position)
    (k : Kind) (rest : List Typ) (v : Val) (save fetchImage i64 : Image)
    (hcheck : checkSave save = true) (hfetch : checkFetch k fetchImage i64 = true)
    (ha : a = areas ap sp s.current_function_stacksize)
    (hp : p = start.consume (proj_sig_args s.current_function.fn_sig))
    (hvar : s.current_function.fn_sig.sig_cc.cc_vararg.isSome = true)
    (h1 : offset_in_range (overflowDisp p s.current_function_stacksize) = true)
    (h2 : offset_in_range (saveDisp s.current_function_stacksize) = true)
    (h10 : r (.IR .R10) = a.save.ptr 0)
    (hal : r (.IR .RAX) = .Vint (I32.repr (p.consume (k.ty::rest)).fp))
    (hrdx : rs (.IR .RDX) = ap.ptr 0) (hrsp : rs (.IR .RSP) = sp.ptr 0)
    (hs : SaveArea a.save m) (hw : Available ap m) (hd : Apart a.ap 24 a.save 176)
    (hin : Incoming a p k r m v) :
    ∃ m₁ m₂ m₃ code rs',
      runSave save r m = some m₁ ∧
      (Asmexpand.expand_builtin_va_start_elf64 .RDX).run s = .ok ((), { s with
        current_code := code.reverse ++ s.current_code }) ∧
      straight ge s.current_function code rs m₁ = .Next rs' m₂ ∧
      runFetch k fetchImage i64 (ap.ptr 0) m₂ = some (v,m₃) ∧
      Updated a (p.advance k.ty) m₂ m₃ ∧
      Mem.unchanged_on (fun b i => a.ap.outside 24 b i ∧ a.save.outside 176 b i) m m₃ := by
  obtain ⟨m₁,m₂,m₃,code,rs',hsv,hem,hex,hr,ht⟩ :=
    first_fetch ge s m r rs ap sp a p k rest v ha hp hvar h1 h2 h10 hal hrdx hrsp hs hw hd hin
  exact ⟨m₁,m₂,m₃,code,rs',(runSave_eq _ _ _ hcheck).trans hsv,hem,hex,
    (runFetch_eq _ _ _ _ _ hfetch).trans hr,ht⟩

end LCC.Runtime.X86.Vararg
