/-
  AArch64 assembly expansion, after aarch64/Asmexpand.ml and the branch
  relaxation of backend/Asmexpandaux.ml. The result keeps every source
  instruction next to the instructions that replace it, so positions before
  and after expansion are related by construction.

  Deviations from upstream, all outside ordinary code:
  * a frame that is not a multiple of 16 bytes, or whose link and return
    address slots are not adjacent, 8-aligned and inside it, is rejected;
  * see `allocate` for a prologue whose upstream form accesses memory
    through a stack pointer that is not 16-aligned;
  * `Ploadsymbol` counts as eight bytes for branch relaxation (upstream: 2).
-/
import LCC.AArch64.Asmgen
import LCC.AArch64.ExtraBuiltins
import LCC.Lib.Maps

namespace LCC.AArch64.Expand
open Asm Asmgen

/-! ## Argument registers and the register save area -/

def typesize4 : Typ → Nat
  | .Tint | .Tany32 | .Tsingle => 4
  | .Tlong | .Tany64 | .Tfloat => 8

def alignNat (n a : Nat) : Nat := (n + a - 1) / a * a

def reserve_stack (abi : Archi.AbiKind) (stk : Nat) (ty : Typ) : Nat :=
  match abi with
  | .AAPCS64 => stk + 8
  | .Apple => alignNat stk (typesize4 ty) + typesize4 ty

/-- Integer registers, floating-point registers and stack bytes taken by
    the fixed parameters. -/
def next_arg_locations (abi : Archi.AbiKind) :
    Nat → Nat → Nat → List Typ → Nat × Nat × Nat
  | ir, fr, stk, [] => (ir, fr, stk)
  | ir, fr, stk, ty :: l =>
    if float_arg ty then
      if fr < 8 then next_arg_locations abi ir (fr + 1) stk l
      else next_arg_locations abi ir fr (reserve_stack abi stk ty) l
    else
      if ir < 8 then next_arg_locations abi (ir + 1) fr stk l
      else next_arg_locations abi ir fr (reserve_stack abi stk ty) l

structure Env where
  abi : Archi.AbiKind
  sg : Signature
  /-- Size in the leading `Pallocframe`, if there is one. -/
  frame : Option Int

def saveArea : Int := 192

/-- AAPCS64 variadic functions spill their argument registers. -/
def Env.saves (e : Env) : Bool := e.sg.sig_cc.cc_vararg.isSome && e.abi == .AAPCS64

def Env.extra (e : Env) : Int := if e.saves then saveArea else 0

/-- `save_parameter_registers`, after the area has been allocated. -/
def saveInts : Nat → Code
  | 0 => [.Pstp .X0 .X1 (.ADimm .XSP (I64.repr 128)), .Pstp .X2 .X3 (.ADimm .XSP (I64.repr 144)),
      .Pstp .X4 .X5 (.ADimm .XSP (I64.repr 160)), .Pstp .X6 .X7 (.ADimm .XSP (I64.repr 176))]
  | 1 => [.Pstrx .X1 (.ADimm .XSP (I64.repr 136)), .Pstp .X2 .X3 (.ADimm .XSP (I64.repr 144)),
      .Pstp .X4 .X5 (.ADimm .XSP (I64.repr 160)), .Pstp .X6 .X7 (.ADimm .XSP (I64.repr 176))]
  | 2 => [.Pstp .X2 .X3 (.ADimm .XSP (I64.repr 144)),
      .Pstp .X4 .X5 (.ADimm .XSP (I64.repr 160)), .Pstp .X6 .X7 (.ADimm .XSP (I64.repr 176))]
  | 3 => [.Pstrx .X3 (.ADimm .XSP (I64.repr 152)),
      .Pstp .X4 .X5 (.ADimm .XSP (I64.repr 160)), .Pstp .X6 .X7 (.ADimm .XSP (I64.repr 176))]
  | 4 => [.Pstp .X4 .X5 (.ADimm .XSP (I64.repr 160)), .Pstp .X6 .X7 (.ADimm .XSP (I64.repr 176))]
  | 5 => [.Pstrx .X5 (.ADimm .XSP (I64.repr 168)), .Pstp .X6 .X7 (.ADimm .XSP (I64.repr 176))]
  | 6 => [.Pstp .X6 .X7 (.ADimm .XSP (I64.repr 176))]
  | 7 => [.Pstrx .X7 (.ADimm .XSP (I64.repr 184))]
  | _ => []

def floatParams : List (Freg × Int) :=
  [(.D0, 0), (.D1, 16), (.D2, 32), (.D3, 48), (.D4, 64), (.D5, 80), (.D6, 96), (.D7, 112)]

def saveFloats (fr : Nat) : Code :=
  (floatParams.drop fr).map fun (r, pos) => .Pstrd r (.ADimm .XSP (I64.repr pos))

def saveRegisters (ir fr : Nat) : Code :=
  .Psubimm .X .XSP .XSP saveArea :: (saveInts ir ++ saveFloats fr)

/-! ## Frames -/

def moveSP (n : Int) : Code := addimm64 .XSP .XSP (I64.repr n) []

/-- What a frame description must satisfy. Asmgen only passes on frames of
    this shape; anything else is refused rather than expanded blindly. -/
def frameOk (sz : Int) (link ra : Ptrofs) : Bool :=
  let l := POfs.unsigned link
  sz % 16 == 0 && l % 8 == 0 && POfs.unsigned ra == l + 8 && decide (l + 16 ≤ sz) &&
    decide (sz + saveArea ≤ I64.max_signed)

/-- The stack pointer moves twice so that STP can reach the link slot.
    Upstream does so for every frame, and uses `sub sp, sp, #sz1` followed by
    `stp x15, x30, [sp]` when `sz1 = sz - link` exceeds 512. If `link` is
    8 modulo 16 (an odd number of stack argument slots) that STP goes through
    a misaligned stack pointer, which faults when SP alignment checking is on.
    In that case the frame is allocated at once and the pair is stored at its
    final address. -/
def allocate (sz : Int) (link : Ptrofs) : Code :=
  let l := POfs.unsigned link
  let sz1 := sz - l
  .Pmov (.RR1 .X15) .XSP ::
    if sz1 ≤ 512 then
      [.Pstp .X15 .X30 (.ADpreincr .XSP (I64.repr (-sz1))), .Pcfi_adjust (I32.repr sz1)] ++
        (if 0 < l then moveSP (-l) ++ [.Pcfi_adjust (I32.repr l)] else [])
    else if l % 16 = 0 then
      moveSP (-sz1) ++ [.Pcfi_adjust (I32.repr sz1), .Pstp .X15 .X30 (.ADimm .XSP I64.zero)] ++
        (if 0 < l then moveSP (-l) ++ [.Pcfi_adjust (I32.repr l)] else [])
    else
      moveSP (-sz) ++ .Pcfi_adjust (I32.repr sz) ::
        (if l ≤ 504 then [.Pstp .X15 .X30 (.ADimm .XSP (I64.repr l))]
        else addimm64 (.RR1 .X16) .XSP (I64.repr l) [.Pstp .X15 .X30 (.ADimm (.RR1 .X16) I64.zero)])

def prologue (e : Env) (sz : Int) (link : Ptrofs) : Code :=
  if e.saves then
    let (ir, fr, _) := next_arg_locations e.abi 0 0 0 (proj_sig_args e.sg)
    -- X15 has to hold the caller's stack pointer, so it is read first.
    .Pmov (.RR1 .X15) .XSP :: saveRegisters ir fr ++ (allocate sz link).tail
  else allocate sz link

/-! ## Variable arguments -/

def va_start_aapcs64 (e : Env) (frame : Int) (r : Ireg) : Code :=
  let (ir, fr, stk) := next_arg_locations e.abi 0 0 0 (proj_sig_args e.sg)
  let size := frame + saveArea
  let stack_ofs := size + stk
  addimm64 (.RR1 .X16) .XSP (I64.repr stack_ofs) [] ++
    .Pstrx .X16 (.ADimm (.RR1 r) (I64.repr 0)) ::
  (if size ≠ stack_ofs then addimm64 (.RR1 .X16) .XSP (I64.repr size) [] else []) ++
    .Pstrx .X16 (.ADimm (.RR1 r) (I64.repr 8)) ::
  addimm64 (.RR1 .X16) .XSP (I64.repr (size - 64)) [] ++
    .Pstrx .X16 (.ADimm (.RR1 r) (I64.repr 16)) ::
  loadimm32 .X16 (I32.repr (-((8 - ir : Int) * 8))) [] ++
    .Pstrw .X16 (.ADimm (.RR1 r) (I64.repr 24)) ::
  loadimm32 .X16 (I32.repr (-((8 - fr : Int) * 16))) [] ++
    [.Pstrw .X16 (.ADimm (.RR1 r) (I64.repr 28))]

def va_start_apple (e : Env) (frame : Int) (r : Ireg) : Code :=
  let (_, _, stk) := next_arg_locations e.abi 0 0 0 (proj_sig_args e.sg)
  addimm64 (.RR1 .X16) .XSP (I64.repr (frame + alignNat stk 8)) [] ++
    [.Pstrx .X16 (.ADimm (.RR1 r) (I64.repr 0))]

def va_start (e : Env) (r : Ireg) : Res Code :=
  if !e.sg.sig_cc.cc_vararg.isSome then
    .error (msg "Fatal error: va_start used in non-vararg function")
  else match e.frame with
    | none => .error (msg "va_start before the stack frame")
    | some frame => .ok (match e.abi with
      | .AAPCS64 => va_start_aapcs64 e frame r
      | .Apple => va_start_apple e frame r)

/-! ## Memory copies -/

def offset_in_range (ofs : Ptrofs) : Bool :=
  let n := I64.signed ofs
  decide (0 ≤ n) && decide (n < 512)

/-- Base register and offset of a small copy, with the code computing them. -/
def memcpy_small_arg (sz : Int) (arg : BuiltinArg Preg) (tmp : Ireg) :
    Res (Code × Iregsp × Ptrofs) :=
  match arg with
  | .BA (.IR r) => .ok ([], .RR1 r, POfs.zero)
  | .BA_addrstack ofs =>
    if offset_in_range ofs && offset_in_range (POfs.add ofs (POfs.repr sz)) &&
        I64.signed ofs % 8 == 0 then .ok ([], .XSP, ofs)
    else .ok (addimm64 (.RR1 tmp) .XSP ofs [], .RR1 tmp, POfs.zero)
  | _ => .error (msg "ill-formed memcpy argument")

/-- One transfer of the widest size that fits, then the remainder. -/
def copySmall : Nat → Iregsp → Ptrofs → Iregsp → Ptrofs → Int → Code
  | 0, _, _, _, _, _ => []
  | fuel + 1, rs, os, rd, od, sz =>
    let next := fun (k : Int) (c : Code) =>
      c ++ copySmall fuel rs (POfs.add os (POfs.repr k)) rd (POfs.add od (POfs.repr k)) (sz - k)
    if 16 ≤ sz then next 16 [.Pldp .X16 .X30 (.ADimm rs os), .Pstp .X16 .X30 (.ADimm rd od)]
    else if 8 ≤ sz then next 8 [.Pldrx .X16 (.ADimm rs os), .Pstrx .X16 (.ADimm rd od)]
    else if 4 ≤ sz then next 4 [.Pldrw .X16 (.ADimm rs os), .Pstrw .X16 (.ADimm rd od)]
    else if 2 ≤ sz then next 2 [.Pldrh .W .X16 (.ADimm rs os), .Pstrh .X16 (.ADimm rd od)]
    else if 1 ≤ sz then next 1 [.Pldrb .W .X16 (.ADimm rs os), .Pstrb .X16 (.ADimm rd od)]
    else []

def memcpySmall (sz : Int) (src dst : BuiltinArg Preg) : Res Code := do
  let tsrc := if dst = .BA (.IR .X17) then Ireg.X15 else .X17
  let tdst := if src = .BA (.IR .X15) then Ireg.X17 else .X15
  let (cs, rsrc, osrc) ← memcpy_small_arg sz src tsrc
  let (cd, rdst, odst) ← memcpy_small_arg sz dst tdst
  return cs ++ cd ++ copySmall 8 rsrc osrc rdst odst sz

def memcpy_big_arg (arg : BuiltinArg Preg) (tmp : Ireg) : Res Code :=
  match arg with
  | .BA (.IR r) => .ok [.Pmov (.RR1 tmp) (.RR1 r)]
  | .BA_addrstack ofs => .ok (addimm64 (.RR1 tmp) .XSP ofs [])
  | _ => .error (msg "ill-formed memcpy argument")

/-- The 16-byte copying loop. -/
def copyLoop (lbl : Label) : Code :=
  [.Plabel lbl,
   .Pldp .X16 .X17 (.ADpostincr (.RR1 .X30) (I64.repr 16)),
   .Pstp .X16 .X17 (.ADpostincr (.RR1 .X14) (I64.repr 16)),
   .Psubimm .W (.RR1 .X15) (.RR1 .X15) 1,
   .Pcbnz .W .X15 lbl]

def copyTail (sz : Int) : Code :=
  (if 8 ≤ sz % 16 then
    [.Pldrx .X16 (.ADpostincr (.RR1 .X30) (I64.repr 8)),
     .Pstrx .X16 (.ADpostincr (.RR1 .X14) (I64.repr 8))] else []) ++
  (if 4 ≤ sz % 8 then
    [.Pldrw .X16 (.ADpostincr (.RR1 .X30) (I64.repr 4)),
     .Pstrw .X16 (.ADpostincr (.RR1 .X14) (I64.repr 4))] else []) ++
  (if 2 ≤ sz % 4 then
    [.Pldrh .W .X16 (.ADpostincr (.RR1 .X30) (I64.repr 2)),
     .Pstrh .X16 (.ADpostincr (.RR1 .X14) (I64.repr 2))] else []) ++
  (if 1 ≤ sz % 2 then
    [.Pldrb .W .X16 (.ADpostincr (.RR1 .X30) (I64.repr 1)),
     .Pstrb .X16 (.ADpostincr (.RR1 .X14) (I64.repr 1))] else [])

def memcpyBig (sz : Int) (src dst : BuiltinArg Preg) (lbl : Label) : Res Code := do
  let cs ← memcpy_big_arg src .X30
  let cd ← memcpy_big_arg dst .X14
  return cs ++ cd ++ loadimm32 .X15 (I32.repr (sz / 16)) [] ++ copyLoop lbl ++ copyTail sz

/-! ## Volatile accesses -/

def vloadAt (chunk : MemoryChunk) (base : Iregsp) (ofs : Ptrofs) (res : BuiltinRes Preg) :
    Res Instruction :=
  let addr := Asm.Addressing.ADimm base (POfs.to_int64 ofs)
  match chunk, res with
  | .Mbool, .BR (.IR r) | .Mint8unsigned, .BR (.IR r) => .ok (.Pldrb .W r addr)
  | .Mint8signed, .BR (.IR r) => .ok (.Pldrsb .W r addr)
  | .Mint16unsigned, .BR (.IR r) => .ok (.Pldrh .W r addr)
  | .Mint16signed, .BR (.IR r) => .ok (.Pldrsh .W r addr)
  | .Mint32, .BR (.IR r) => .ok (.Pldrw r addr)
  | .Mint64, .BR (.IR r) => .ok (.Pldrx r addr)
  | .Mfloat32, .BR (.FR r) => .ok (.Pldrs r addr)
  | .Mfloat64, .BR (.FR r) => .ok (.Pldrd r addr)
  | _, _ => .error (msg "ill-formed volatile load")

def vstoreAt (chunk : MemoryChunk) (base : Iregsp) (ofs : Ptrofs) (src : BuiltinArg Preg) :
    Res Instruction :=
  let addr := Asm.Addressing.ADimm base (POfs.to_int64 ofs)
  match chunk, src with
  | .Mbool, .BA (.IR r) | .Mint8signed, .BA (.IR r) | .Mint8unsigned, .BA (.IR r) =>
    .ok (.Pstrb r addr)
  | .Mint16signed, .BA (.IR r) | .Mint16unsigned, .BA (.IR r) => .ok (.Pstrh r addr)
  | .Mint32, .BA (.IR r) => .ok (.Pstrw r addr)
  | .Mint64, .BA (.IR r) => .ok (.Pstrx r addr)
  | .Mfloat32, .BA (.FR r) => .ok (.Pstrs r addr)
  | .Mfloat64, .BA (.FR r) => .ok (.Pstrd r addr)
  | _, _ => .error (msg "ill-formed volatile store")

/-- Address a volatile access directly or through X16. -/
def volatileAccess (chunk : MemoryChunk) (arg : BuiltinArg Preg)
    (access : Iregsp → Ptrofs → Res Instruction) : Res Code :=
  let offset := fun (base : Iregsp) (ofs : Ptrofs) =>
    if offset_representable (size_chunk chunk) (POfs.to_int64 ofs) then do
      return [← access base ofs]
    else do
      return addimm64 (.RR1 .X16) base (POfs.to_int64 ofs) [← access (.RR1 .X16) POfs.zero]
  match arg with
  | .BA (.IR addr) => do return [← access (.RR1 addr) POfs.zero]
  | .BA_addrstack ofs => offset .XSP ofs
  | .BA_addptr (.BA (.IR addr)) (.BA_long ofs) => offset (.RR1 addr) (POfs.of_int64 ofs)
  | _ => .error (msg "ill-formed volatile address")

/-! ## Inline builtins -/

/-- Builtins without arguments. -/
def inlineNone : List (String × Code) :=
  [("__builtin_unreachable", [])]

/-- Builtins from one integer register to another. -/
def inlineInt (r a : Ireg) : List (String × Code) :=
  [("__builtin_bswap", [.Prev .W r a]), ("__builtin_bswap32", [.Prev .W r a]),
   ("__builtin_bswap64", [.Prev .X r a]),
   ("__builtin_bswap16", [.Prev16 .W r a, .Pandimm .W r (.RR0 r) 0xffff])]

def inlineFloat (r a : Freg) : List (String × Code) :=
  [("__builtin_fsqrt", [.Pfsqrt .D r a]), ("__builtin_sqrt", [.Pfsqrt .D r a])]

def expandInline (e : Env) (name : String) (args : List (BuiltinArg Preg)) (res : BuiltinRes Preg) :
    Res Code :=
  let find := fun (table : List (String × Code)) => match table.lookup name with
    | some c => Res.ok c
    | none => .error (msg ("unrecognized builtin " ++ name))
  match args with
  | [] => find inlineNone
  | [.BA (.IR a)] =>
    if name = "__builtin_va_start" then va_start e a
    else match res with
      | .BR (.IR r) => find (inlineInt r a)
      | _ => find []
  | [.BA (.FR a)] => match res with
    | .BR (.FR r) => find (inlineFloat r a)
    | _ => find []
  | _ => find []

/-- The code of the builtins that CompCert gives no meaning. -/
def extraBody (b : ExtraBuiltin) (args : List (BuiltinArg Preg)) (res : BuiltinRes Preg) : Res Code :=
  let size := fun (sz : Bool) => if sz then Isize.X else .W
  match b, args, res with
  | .clz sz, [.BA (.IR a)], .BR (.IR r) => .ok [.Pclz (size sz) r a]
  | .cls sz, [.BA (.IR a)], .BR (.IR r) => .ok [.Pcls (size sz) r a]
  | .ctz sz, [.BA (.IR a)], .BR (.IR r) => .ok [.Prbit (size sz) r a, .Pclz (size sz) r r]
  | .fmadd, [.BA (.FR a), .BA (.FR b), .BA (.FR c)], .BR (.FR r) => .ok [.Pfmadd .D r a b c]
  | .fmsub, [.BA (.FR a), .BA (.FR b), .BA (.FR c)], .BR (.FR r) => .ok [.Pfmsub .D r a b c]
  | .fnmadd, [.BA (.FR a), .BA (.FR b), .BA (.FR c)], .BR (.FR r) => .ok [.Pfnmadd .D r a b c]
  | .fnmsub, [.BA (.FR a), .BA (.FR b), .BA (.FR c)], .BR (.FR r) => .ok [.Pfnmsub .D r a b c]
  | .fmax, [.BA (.FR a), .BA (.FR b)], .BR (.FR r) => .ok [.Pfmax .D r a b]
  | .fmin, [.BA (.FR a), .BA (.FR b)], .BR (.FR r) => .ok [.Pfmin .D r a b]
  | .membar, [], _ => .ok []
  | .nop, [], _ => .ok [.Pnop]
  | _, _, _ => .error (msg "ill-formed builtin")

def annotVal (kind : Pos) (txt : String) (targ : Typ) (args : List (BuiltinArg Preg))
    (res : BuiltinRes Preg) : Res Code :=
  let mark := Instruction.Pbuiltin (.EF_annot kind txt [targ]) args .BR_none
  match args, res with
  | [.BA (.IR src)], .BR (.IR dst) =>
    .ok (mark :: if dst = src then [] else [.Pmov (.RR1 dst) (.RR1 src)])
  | [.BA (.FR src)], .BR (.FR dst) =>
    .ok (mark :: if dst = src then [] else [.Pfmov dst src])
  | _, _ => .error (msg "ill-formed __builtin_annot_val")

/-- Block copies, volatile accesses and the builtins without a meaning in
    CompCert. `Expanded` specifies these by the semantics of external
    functions and does not execute their code. -/
def specified : ExternalFunction → Bool
  | .EF_vload _ | .EF_vstore _ | .EF_memcpy .. => true
  | .EF_builtin name sg => (ExtraBuiltin.lookup name sg).isSome
  | _ => false

/-- The code that belongs to a builtin that stays as a mark in the expanded
    code. Only a large copy uses the label `lbl`. -/
def builtinBody (lbl : Label) (ef : ExternalFunction) (args : List (BuiltinArg Preg))
    (res : BuiltinRes Preg) : Res Code :=
  match ef with
  | .EF_vload chunk =>
    match args with
    | [a] => volatileAccess chunk a (vloadAt chunk · · res)
    | _ => .error (msg "ill-formed volatile load")
  | .EF_vstore chunk =>
    match args with
    | [a, src] => volatileAccess chunk a (vstoreAt chunk · · src)
    | _ => .error (msg "ill-formed volatile store")
  | .EF_memcpy sz _ =>
    match args with
    | [dst, src] => if sz < 64 then memcpySmall sz src dst else memcpyBig sz src dst lbl
    | _ => .error (msg "ill-formed memcpy")
  | .EF_builtin name sg =>
    match ExtraBuiltin.lookup name sg with
    | some b => extraBody b args res
    | none => .ok []
  | _ => .ok []

/-- Expansion of a builtin. The mark in front of the code of a `specified`
    builtin takes no space, and `erase` drops it. -/
def expandBuiltin (e : Env) (lbl : Label) (ef : ExternalFunction)
    (args : List (BuiltinArg Preg)) (res : BuiltinRes Preg) : Res Code :=
  match ef with
  | .EF_builtin name sg =>
    if specified ef then (builtinBody lbl ef args res).bind fun body => .ok (.Pbuiltin ef args res :: body)
    else expandInline e name args res
  | .EF_annot_val kind txt targ => annotVal kind txt targ args res
  | .EF_vload _ | .EF_vstore _ | .EF_memcpy .. | .EF_annot .. | .EF_debug .. | .EF_inline_asm .. =>
    (builtinBody lbl ef args res).bind fun body => .ok (.Pbuiltin ef args res :: body)
  | _ => .error (msg "unexpected external function in a builtin")

/-! ## Functions -/

def lbl_follows : Code → Bool
  | .Pbuiltin (.EF_debug ..) _ _ :: rest => lbl_follows rest
  | .Plabel _ :: _ => true
  | _ => false

/-- The replacement of `i`, given the code after it. `Pcvtx2w` generates no
    machine instruction; it stays as a zero-byte note that the upper half of
    the register is no longer meaningful, and `erase` drops it too. -/
def expandInstr (e : Env) (lbl : Label) (i : Instruction) (rest : Code) : Res Code :=
  match i with
  | .Pallocframe sz link ra =>
    if frameOk sz link ra then .ok (prologue e sz link) else .error (msg "unsupported stack frame")
  | .Pfreeframe sz _ => .ok (moveSP (sz + e.extra))
  | .Pbuiltin (.EF_annot kind txt targs) args res =>
    .ok (.Pbuiltin (.EF_annot kind txt targs) args res ::
      if kind.toNat == 2 && lbl_follows rest then [.Pnop] else [])
  | .Pbuiltin ef args res => expandBuiltin e lbl ef args res
  | i => .ok [i]

abbrev Group := Instruction × Code

/-- The first label above every defined label, as in `new_label`. -/
def fresh (c : Code) : Label :=
  c.foldl (fun next i => match i with
    | .Plabel l => if l.toNat < next.toNat then next else l.succ
    | _ => next) Pos.xH

/-- A label is reserved for each instruction, used or not. Only the order of
    first use matters for the printed text. -/
def expandGroups (e : Env) : Label → Code → Res (List Group)
  | _, [] => .ok []
  | lbl, i :: rest => do
    let c ← expandInstr e lbl i rest
    let gs ← expandGroups e lbl.succ rest
    return (i, c) :: gs

def flatten (gs : List Group) : Code := gs.flatMap Prod.snd

/-! ## Branch relaxation -/

def negate_testcond : Testcond → Testcond
  | .TCeq => .TCne | .TCne => .TCeq | .TChs => .TClo | .TClo => .TChs
  | .TCmi => .TCpl | .TCpl => .TCmi | .TChi => .TCls | .TCls => .TChi
  | .TCge => .TClt | .TClt => .TCge | .TCgt => .TCle | .TCle => .TCgt

/-- Bound on the statements of an inline assembly text. -/
def asmStatements (txt : String) : Nat :=
  1 + (txt.toList.filter fun c => c == '\n' || c == ';').length

/-- Bytes, possibly over-estimated. -/
def instrSize : Instruction → Int
  | .Pfmovimmd .. | .Pfmovimms .. | .Ploadsymbol .. => 8
  | .Pbtbl _ tbl => 12 + 4 * (tbl.length : Int)
  | .Plabel _ | .Pcfi_adjust _ | .Pcfi_rel_offset _ | .Pcvtx2w _ => 0
  | .Pbuiltin (.EF_inline_asm txt _ _) _ _ => 4 * (asmStatements txt : Int)
  | .Pbuiltin .. => 0
  | _ => 4

def codeSize (c : Code) : Int := c.foldl (fun n i => n + instrSize i) 0

/-! ## Exact sizes -/

/-- `FMOV` has an immediate form for this constant. -/
def fmovImmediate64 (bits : Int64) : Bool :=
  let exp : Int := ((bits.toNat / 2 ^ 52) % 2048 : Nat) - 1023
  let mant := bits.toNat % 2 ^ 52
  decide (-3 ≤ exp) && decide (exp ≤ 4) && mant % 2 ^ 48 == 0

def fmovImmediate32 (bits : Int32) : Bool :=
  let exp : Int := ((bits.toNat / 2 ^ 23) % 256 : Nat) - 127
  let mant := bits.toNat % 2 ^ 23
  decide (-3 ≤ exp) && decide (exp ≤ 4) && mant % 2 ^ 19 == 0

/-- Bytes that an instruction of expanded code occupies. Inline assembly
    counts as empty: its size is not known. -/
def byteSize : Instruction → Nat
  | .Pfmovimmd _ f => if fmovImmediate64 (Float.to_bits f) then 4 else 8
  | .Pfmovimms _ f => if fmovImmediate32 (Float32'.to_bits f) then 4 else 8
  | .Ploadsymbol .. => 8
  | .Pbtbl _ tbl => 12 + 4 * tbl.length
  | .Plabel _ | .Pcfi_adjust _ | .Pcfi_rel_offset _ | .Pcvtx2w _ | .Pbuiltin .. => 0
  | _ => 4

/-- Bytes of a code sequence. -/
def bytes : Code → Nat
  | [] => 0
  | i :: c => byteSize i + bytes c

/-! ## Relaxation -/

def labelMap (tbl : PTree.t Int) (pc : Int) : List Group → PTree.t Int
  | [] => tbl
  | (_, c) :: gs =>
    let tbl := match c with
      | [.Plabel l] => PTree.set l pc tbl
      | _ => tbl
    labelMap tbl (pc + codeSize c) gs

def overflows (tbl : PTree.t Int) (pc : Int) (lbl : Label) (range : Int) : Bool :=
  match PTree.get lbl tbl with
  | some dst => decide (dst - pc < -range) || decide (range ≤ dst - pc)
  | none => false

/-- The long form of a conditional branch, with its reach in bytes. -/
def relaxed (l' : Label) : Instruction → Option (Label × Int × Code)
  | .Pbc c l => some (l, 0x100000, [.Pbc (negate_testcond c) l', .Pb l, .Plabel l'])
  | .Pcbnz sz r l => some (l, 0x100000, [.Pcbz sz r l', .Pb l, .Plabel l'])
  | .Pcbz sz r l => some (l, 0x100000, [.Pcbnz sz r l', .Pb l, .Plabel l'])
  | .Ptbnz sz r n l => some (l, 0x8000, [.Ptbz sz r n l', .Pb l, .Plabel l'])
  | .Ptbz sz r n l => some (l, 0x8000, [.Ptbnz sz r n l', .Pb l, .Plabel l'])
  | _ => none

/-- One pass; the flag tells whether some branch was replaced. Group `n` uses
    the label reserved for it, which its expansion has not used. -/
def relaxPass (tbl : PTree.t Int) (lbl : Label) (pc : Int) : List Group → Bool × List Group
  | [] => (false, [])
  | (i, c) :: gs =>
    let (changed, gs') := relaxPass tbl lbl.succ (pc + codeSize c) gs
    match c, relaxed lbl i with
    | [_], some (target, range, long) =>
      if overflows tbl pc target range then (true, (i, long) :: gs')
      else (changed, (i, c) :: gs')
    | _, _ => (changed, (i, c) :: gs')

def relax (lbl : Label) : Nat → List Group → Res (List Group)
  | 0, _ => .error (msg "branch relaxation does not terminate")
  | fuel + 1, gs =>
    match relaxPass (labelMap (PTree.empty Int) 0 gs) lbl 0 gs with
    | (false, _) => .ok gs
    | (true, gs') => relax lbl fuel gs'

def envOf (abi : Archi.AbiKind) (f : Asm.Function) : Env where
  abi
  sg := f.fn_sig
  frame := match f.fn_code with
    | .Pallocframe sz _ _ :: _ => some sz
    | _ => none

/-- All groups of a function, in final form. -/
def groups (abi : Archi.AbiKind) (f : Asm.Function) : Res (List Group) := do
  let gs ← expandGroups (envOf abi f) (fresh f.fn_code) f.fn_code
  relax (fresh f.fn_code) (f.fn_code.length + 1) gs

def expand_function (abi : Archi.AbiKind) (f : Asm.Function) : Res Asm.Function := do
  let gs ← groups abi f
  if POfs.max_unsigned < max (list_length_z (flatten gs)) (bytes (flatten gs)) then .error (msg "code size exceeded")
  else return ⟨f.fn_sig, flatten gs⟩

def expand_fundef (abi : Archi.AbiKind) := transf_partial_fundef (expand_function abi)

/-- Expansion of a whole program, with register-view notes. -/
def expand_program (abi : Archi.AbiKind) (p : Asm.Program) : Res Asm.Program :=
  transform_partial_program (expand_fundef abi) p

/-! ## Erasing the notes -/

def emitsNothing : Instruction → Bool
  | .Pcvtx2w _ => true
  | .Pbuiltin ef _ _ => specified ef
  | _ => false

/-- The instruction list that upstream's `expand_function` returns. -/
def erase (c : Code) : Code := c.filter fun i => !emitsNothing i

end LCC.AArch64.Expand
