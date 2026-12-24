/- Compile Linear programs dumped by upstream CompCert down to assembly text.

   usage: lean --run tests/AArch64Compare.lean linux|macos DUMP OUT [DUMP OUT ...]
          lean --run tests/AArch64Compare.lean coverage linux|macos DUMP ...
          lean --run tests/AArch64Compare.lean load linux|macos DUMP ...
          lean --run tests/AArch64Compare.lean image linux|macos DUMP OUT [...]
          lean --run tests/AArch64Compare.lean words linux|macos DUMP ADDRESSES OUT [...]

   The second form tells which programs the expansion proof covers, the third
   which of them the verified loader accepts; those are then run from memory
   by the machine model up to the first call of a library function. The fourth
   writes the first state for tests/aarch64-image.py, with the memory in
   OUT.bin. The last writes the machine words of every function, given a file with the lines
   `symbol NAME ADDRESS` and `double|single BITS ADDRESS` (decimal numbers).

   tests/aarch64-compare.sh compares the results with upstream's own output. -/
import LCC.AArch64.ExpandedBackend
import LCC.AArch64.PrintAsm
import LCC.AArch64.Machine.Loader
import Lean.Data.PersistentHashMap

namespace LCC.AArch64.Dump

inductive Sexp where
  | node (name : String) (args : List Sexp)
  | list (items : List Sexp)
  | str (s : String)
  deriving Inhabited

def Sexp.head : Sexp → String
  | .node s args => s!"{s} with {args.length} arguments"
  | .list l => s!"list of {l.length}"
  | .str s => s!"string {s}"

partial def tokens (s : String) : Array String := Id.run do
  let mut out := #[]
  let mut cur := ""
  let mut quoted := false
  for c in s.toList do
    if quoted then
      if c == '"' then out := out.push ("\"" ++ cur); cur := ""; quoted := false
      else cur := cur.push c
    else if c == '"' then quoted := true
    else if c == '(' || c == ')' || c == '[' || c == ']' || c.isWhitespace then
      if !cur.isEmpty then out := out.push cur; cur := ""
      if !c.isWhitespace then out := out.push c.toString
    else cur := cur.push c
  if !cur.isEmpty then out := out.push cur
  return out

def hexDigit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

def unescape : List Char → List Char
  | '\\' :: a :: b :: rest => Char.ofNat (hexDigit a * 16 + hexDigit b) :: unescape rest
  | c :: rest => c :: unescape rest
  | [] => []

/-- An explicit stack of open brackets keeps this linear. -/
def parse (toks : Array String) : Except String (List Sexp) := do
  let mut stack : List (Bool × List Sexp) := []
  let mut cur : List Sexp := []
  for t in toks do
    match t with
    | "(" => stack := (true, cur) :: stack; cur := []
    | "[" => stack := (false, cur) :: stack; cur := []
    | ")" | "]" =>
      match stack with
      | [] => throw "unbalanced"
      | (paren, up) :: rest =>
        let items := cur.reverse
        let s ← if paren then match items with
            | .node n [] :: args => pure (Sexp.node n args)
            | _ => throw "no constructor"
          else pure (.list items)
        cur := s :: up
        stack := rest
    | _ =>
      cur := (if t.startsWith "\"" then .str (String.ofList (unescape (t.toList.drop 1)))
        else .node t []) :: cur
  if stack.isEmpty then return cur.reverse else throw "unbalanced"

class Read (α : Type) where
  read : Sexp → Except String α
export Read (read)

instance : Read Int := ⟨fun
  | .node s [] => match s.toInt? with
    | some n => return n
    | none => throw s!"number: {s}"
  | s => throw s!"number: {s.head}"⟩
instance : Read Nat := ⟨fun s => return (← read (α := Int) s).toNat⟩
instance : Read Pos := ⟨fun s => return Pos.ofNat (← read (α := Nat) s)⟩
instance {n} : Read (BitVec n) := ⟨fun s => return BitVec.ofInt n (← read s)⟩
instance : Read Float := ⟨fun s => return Float.of_bits (← read s)⟩
instance : Read Float32' := ⟨fun s => return Float32'.of_bits (← read s)⟩
instance : Read Amount32 := ⟨fun s => do
  let n : Int32 ← read s
  if h : n.toNat < 32 then return ⟨n, h⟩ else throw "amount32"⟩
instance : Read Amount64 := ⟨fun s => do
  let n : Int32 ← read s
  if h : n.toNat < 64 then return ⟨n, h⟩ else throw "amount64"⟩
instance : Read Bool := ⟨fun
  | .node "true" [] => return true
  | .node "false" [] => return false
  | s => throw s!"bool: {s.head}"⟩
instance : Read String := ⟨fun | .str s => return s | s => throw s!"string: {s.head}"⟩
instance {α} [Read α] : Read (List α) :=
  ⟨fun | .list l => l.mapM read | s => throw s!"list: {s.head}"⟩
instance {α} [Read α] : Read (Option α) := ⟨fun
  | .node "None" [] => return none
  | .node "Some" [x] => return some (← read x)
  | s => throw s!"option: {s.head}"⟩
instance {α β} [Read α] [Read β] : Read (α ⊕ β) := ⟨fun
  | .node "inl" [x] => return .inl (← read x)
  | .node "inr" [x] => return .inr (← read x)
  | s => throw s!"sum: {s.head}"⟩

variable {α : Type}

-- BEGIN GENERATED
def typ : Sexp → Except String Typ
  | .node "Tint" [] => return .Tint
  | .node "Tfloat" [] => return .Tfloat
  | .node "Tlong" [] => return .Tlong
  | .node "Tsingle" [] => return .Tsingle
  | .node "Tany32" [] => return .Tany32
  | .node "Tany64" [] => return .Tany64
  | s => throw s!"typ: {s.head}"
instance : Read Typ := ⟨typ⟩

def xtype : Sexp → Except String Xtype
  | .node "Xbool" [] => return .Xbool
  | .node "Xint8signed" [] => return .Xint8signed
  | .node "Xint8unsigned" [] => return .Xint8unsigned
  | .node "Xint16signed" [] => return .Xint16signed
  | .node "Xint16unsigned" [] => return .Xint16unsigned
  | .node "Xint" [] => return .Xint
  | .node "Xfloat" [] => return .Xfloat
  | .node "Xlong" [] => return .Xlong
  | .node "Xsingle" [] => return .Xsingle
  | .node "Xptr" [] => return .Xptr
  | .node "Xany32" [] => return .Xany32
  | .node "Xany64" [] => return .Xany64
  | .node "Xvoid" [] => return .Xvoid
  | s => throw s!"xtype: {s.head}"
instance : Read Xtype := ⟨xtype⟩

instance : Read Signature := ⟨fun
  | .node "signature" [args, res, va, unproto, structret] =>
    return ⟨← read args, ← read res, ⟨← read va, ← read unproto, ← read structret⟩⟩
  | s => throw s!"signature: {s.head}"⟩

def memory_chunk : Sexp → Except String MemoryChunk
  | .node "Mbool" [] => return .Mbool
  | .node "Mint8signed" [] => return .Mint8signed
  | .node "Mint8unsigned" [] => return .Mint8unsigned
  | .node "Mint16signed" [] => return .Mint16signed
  | .node "Mint16unsigned" [] => return .Mint16unsigned
  | .node "Mint32" [] => return .Mint32
  | .node "Mint64" [] => return .Mint64
  | .node "Mfloat32" [] => return .Mfloat32
  | .node "Mfloat64" [] => return .Mfloat64
  | .node "Many32" [] => return .Many32
  | .node "Many64" [] => return .Many64
  | s => throw s!"memory_chunk: {s.head}"
instance : Read MemoryChunk := ⟨memory_chunk⟩

def init_data : Sexp → Except String InitData
  | .node "Init_int8" [x0] => return .Init_int8 (← read x0)
  | .node "Init_int16" [x0] => return .Init_int16 (← read x0)
  | .node "Init_int32" [x0] => return .Init_int32 (← read x0)
  | .node "Init_int64" [x0] => return .Init_int64 (← read x0)
  | .node "Init_float32" [x0] => return .Init_float32 (← read x0)
  | .node "Init_float64" [x0] => return .Init_float64 (← read x0)
  | .node "Init_space" [x0] => return .Init_space (← read x0)
  | .node "Init_addrof" [x0, x1] => return .Init_addrof (← read x0) (← read x1)
  | s => throw s!"init_data: {s.head}"
instance : Read InitData := ⟨init_data⟩

def external_function : Sexp → Except String ExternalFunction
  | .node "EF_external" [x0, x1] => return .EF_external (← read x0) (← read x1)
  | .node "EF_builtin" [x0, x1] => return .EF_builtin (← read x0) (← read x1)
  | .node "EF_runtime" [x0, x1] => return .EF_runtime (← read x0) (← read x1)
  | .node "EF_vload" [x0] => return .EF_vload (← read x0)
  | .node "EF_vstore" [x0] => return .EF_vstore (← read x0)
  | .node "EF_malloc" [] => return .EF_malloc
  | .node "EF_free" [] => return .EF_free
  | .node "EF_memcpy" [x0, x1] => return .EF_memcpy (← read x0) (← read x1)
  | .node "EF_annot" [x0, x1, x2] => return .EF_annot (← read x0) (← read x1) (← read x2)
  | .node "EF_annot_val" [x0, x1, x2] => return .EF_annot_val (← read x0) (← read x1) (← read x2)
  | .node "EF_inline_asm" [x0, x1, x2] => return .EF_inline_asm (← read x0) (← read x1) (← read x2)
  | .node "EF_debug" [x0, x1, x2] => return .EF_debug (← read x0) (← read x1) (← read x2)
  | s => throw s!"external_function: {s.head}"
instance : Read ExternalFunction := ⟨external_function⟩

partial def builtin_arg [Read α] : Sexp → Except String (BuiltinArg α)
  | .node "BA" [x0] => return .BA (← read x0)
  | .node "BA_int" [x0] => return .BA_int (← read x0)
  | .node "BA_long" [x0] => return .BA_long (← read x0)
  | .node "BA_float" [x0] => return .BA_float (← read x0)
  | .node "BA_single" [x0] => return .BA_single (← read x0)
  | .node "BA_loadstack" [x0, x1] => return .BA_loadstack (← read x0) (← read x1)
  | .node "BA_addrstack" [x0] => return .BA_addrstack (← read x0)
  | .node "BA_loadglobal" [x0, x1, x2] => return .BA_loadglobal (← read x0) (← read x1) (← read x2)
  | .node "BA_addrglobal" [x0, x1] => return .BA_addrglobal (← read x0) (← read x1)
  | .node "BA_splitlong" [x0, x1] => return .BA_splitlong (← builtin_arg x0) (← builtin_arg x1)
  | .node "BA_addptr" [x0, x1] => return .BA_addptr (← builtin_arg x0) (← builtin_arg x1)
  | s => throw s!"builtin_arg: {s.head}"
instance [Read α] : Read (BuiltinArg α) := ⟨builtin_arg⟩

partial def builtin_res [Read α] : Sexp → Except String (BuiltinRes α)
  | .node "BR" [x0] => return .BR (← read x0)
  | .node "BR_none" [] => return .BR_none
  | .node "BR_splitlong" [x0, x1] => return .BR_splitlong (← builtin_res x0) (← builtin_res x1)
  | s => throw s!"builtin_res: {s.head}"
instance [Read α] : Read (BuiltinRes α) := ⟨builtin_res⟩

def mreg : Sexp → Except String Mreg
  | .node "R0" [] => return .R0
  | .node "R1" [] => return .R1
  | .node "R2" [] => return .R2
  | .node "R3" [] => return .R3
  | .node "R4" [] => return .R4
  | .node "R5" [] => return .R5
  | .node "R6" [] => return .R6
  | .node "R7" [] => return .R7
  | .node "R8" [] => return .R8
  | .node "R9" [] => return .R9
  | .node "R10" [] => return .R10
  | .node "R11" [] => return .R11
  | .node "R12" [] => return .R12
  | .node "R13" [] => return .R13
  | .node "R14" [] => return .R14
  | .node "R15" [] => return .R15
  | .node "R17" [] => return .R17
  | .node "R19" [] => return .R19
  | .node "R20" [] => return .R20
  | .node "R21" [] => return .R21
  | .node "R22" [] => return .R22
  | .node "R23" [] => return .R23
  | .node "R24" [] => return .R24
  | .node "R25" [] => return .R25
  | .node "R26" [] => return .R26
  | .node "R27" [] => return .R27
  | .node "R28" [] => return .R28
  | .node "R29" [] => return .R29
  | .node "F0" [] => return .F0
  | .node "F1" [] => return .F1
  | .node "F2" [] => return .F2
  | .node "F3" [] => return .F3
  | .node "F4" [] => return .F4
  | .node "F5" [] => return .F5
  | .node "F6" [] => return .F6
  | .node "F7" [] => return .F7
  | .node "F8" [] => return .F8
  | .node "F9" [] => return .F9
  | .node "F10" [] => return .F10
  | .node "F11" [] => return .F11
  | .node "F12" [] => return .F12
  | .node "F13" [] => return .F13
  | .node "F14" [] => return .F14
  | .node "F15" [] => return .F15
  | .node "F16" [] => return .F16
  | .node "F17" [] => return .F17
  | .node "F18" [] => return .F18
  | .node "F19" [] => return .F19
  | .node "F20" [] => return .F20
  | .node "F21" [] => return .F21
  | .node "F22" [] => return .F22
  | .node "F23" [] => return .F23
  | .node "F24" [] => return .F24
  | .node "F25" [] => return .F25
  | .node "F26" [] => return .F26
  | .node "F27" [] => return .F27
  | .node "F28" [] => return .F28
  | .node "F29" [] => return .F29
  | .node "F30" [] => return .F30
  | .node "F31" [] => return .F31
  | s => throw s!"mreg: {s.head}"
instance : Read Mreg := ⟨mreg⟩

def comparison : Sexp → Except String Comparison
  | .node "Ceq" [] => return .Ceq
  | .node "Cne" [] => return .Cne
  | .node "Clt" [] => return .Clt
  | .node "Cle" [] => return .Cle
  | .node "Cgt" [] => return .Cgt
  | .node "Cge" [] => return .Cge
  | s => throw s!"comparison: {s.head}"
instance : Read Comparison := ⟨comparison⟩

def shift : Sexp → Except String Shift
  | .node "Slsl" [] => return .Slsl
  | .node "Slsr" [] => return .Slsr
  | .node "Sasr" [] => return .Sasr
  | .node "Sror" [] => return .Sror
  | s => throw s!"shift: {s.head}"
instance : Read Shift := ⟨shift⟩

def extension : Sexp → Except String Extension
  | .node "Xsgn32" [] => return .Xsgn32
  | .node "Xuns32" [] => return .Xuns32
  | s => throw s!"extension: {s.head}"
instance : Read Extension := ⟨extension⟩

def condition : Sexp → Except String Condition
  | .node "Ccomp" [x0] => return .Ccomp (← read x0)
  | .node "Ccompu" [x0] => return .Ccompu (← read x0)
  | .node "Ccompimm" [x0, x1] => return .Ccompimm (← read x0) (← read x1)
  | .node "Ccompuimm" [x0, x1] => return .Ccompuimm (← read x0) (← read x1)
  | .node "Ccompshift" [x0, x1, x2] => return .Ccompshift (← read x0) (← read x1) (← read x2)
  | .node "Ccompushift" [x0, x1, x2] => return .Ccompushift (← read x0) (← read x1) (← read x2)
  | .node "Cmaskzero" [x0] => return .Cmaskzero (← read x0)
  | .node "Cmasknotzero" [x0] => return .Cmasknotzero (← read x0)
  | .node "Ccompl" [x0] => return .Ccompl (← read x0)
  | .node "Ccomplu" [x0] => return .Ccomplu (← read x0)
  | .node "Ccomplimm" [x0, x1] => return .Ccomplimm (← read x0) (← read x1)
  | .node "Ccompluimm" [x0, x1] => return .Ccompluimm (← read x0) (← read x1)
  | .node "Ccomplshift" [x0, x1, x2] => return .Ccomplshift (← read x0) (← read x1) (← read x2)
  | .node "Ccomplushift" [x0, x1, x2] => return .Ccomplushift (← read x0) (← read x1) (← read x2)
  | .node "Cmasklzero" [x0] => return .Cmasklzero (← read x0)
  | .node "Cmasklnotzero" [x0] => return .Cmasklnotzero (← read x0)
  | .node "Ccompf" [x0] => return .Ccompf (← read x0)
  | .node "Cnotcompf" [x0] => return .Cnotcompf (← read x0)
  | .node "Ccompfzero" [x0] => return .Ccompfzero (← read x0)
  | .node "Cnotcompfzero" [x0] => return .Cnotcompfzero (← read x0)
  | .node "Ccompfs" [x0] => return .Ccompfs (← read x0)
  | .node "Cnotcompfs" [x0] => return .Cnotcompfs (← read x0)
  | .node "Ccompfszero" [x0] => return .Ccompfszero (← read x0)
  | .node "Cnotcompfszero" [x0] => return .Cnotcompfszero (← read x0)
  | s => throw s!"condition: {s.head}"
instance : Read Condition := ⟨condition⟩

def operation : Sexp → Except String Operation
  | .node "Omove" [] => return .Omove
  | .node "Ointconst" [x0] => return .Ointconst (← read x0)
  | .node "Olongconst" [x0] => return .Olongconst (← read x0)
  | .node "Ofloatconst" [x0] => return .Ofloatconst (← read x0)
  | .node "Osingleconst" [x0] => return .Osingleconst (← read x0)
  | .node "Oaddrsymbol" [x0, x1] => return .Oaddrsymbol (← read x0) (← read x1)
  | .node "Oaddrstack" [x0] => return .Oaddrstack (← read x0)
  | .node "Oshift" [x0, x1] => return .Oshift (← read x0) (← read x1)
  | .node "Oadd" [] => return .Oadd
  | .node "Oaddshift" [x0, x1] => return .Oaddshift (← read x0) (← read x1)
  | .node "Oaddimm" [x0] => return .Oaddimm (← read x0)
  | .node "Oneg" [] => return .Oneg
  | .node "Onegshift" [x0, x1] => return .Onegshift (← read x0) (← read x1)
  | .node "Osub" [] => return .Osub
  | .node "Osubshift" [x0, x1] => return .Osubshift (← read x0) (← read x1)
  | .node "Omul" [] => return .Omul
  | .node "Omuladd" [] => return .Omuladd
  | .node "Omulsub" [] => return .Omulsub
  | .node "Odiv" [] => return .Odiv
  | .node "Odivu" [] => return .Odivu
  | .node "Oand" [] => return .Oand
  | .node "Oandshift" [x0, x1] => return .Oandshift (← read x0) (← read x1)
  | .node "Oandimm" [x0] => return .Oandimm (← read x0)
  | .node "Oor" [] => return .Oor
  | .node "Oorshift" [x0, x1] => return .Oorshift (← read x0) (← read x1)
  | .node "Oorimm" [x0] => return .Oorimm (← read x0)
  | .node "Oxor" [] => return .Oxor
  | .node "Oxorshift" [x0, x1] => return .Oxorshift (← read x0) (← read x1)
  | .node "Oxorimm" [x0] => return .Oxorimm (← read x0)
  | .node "Onot" [] => return .Onot
  | .node "Onotshift" [x0, x1] => return .Onotshift (← read x0) (← read x1)
  | .node "Obic" [] => return .Obic
  | .node "Obicshift" [x0, x1] => return .Obicshift (← read x0) (← read x1)
  | .node "Oorn" [] => return .Oorn
  | .node "Oornshift" [x0, x1] => return .Oornshift (← read x0) (← read x1)
  | .node "Oeqv" [] => return .Oeqv
  | .node "Oeqvshift" [x0, x1] => return .Oeqvshift (← read x0) (← read x1)
  | .node "Oshl" [] => return .Oshl
  | .node "Oshr" [] => return .Oshr
  | .node "Oshru" [] => return .Oshru
  | .node "Oshrximm" [x0] => return .Oshrximm (← read x0)
  | .node "Ozext" [x0] => return .Ozext (← read x0)
  | .node "Osext" [x0] => return .Osext (← read x0)
  | .node "Oshlzext" [x0, x1] => return .Oshlzext (← read x0) (← read x1)
  | .node "Oshlsext" [x0, x1] => return .Oshlsext (← read x0) (← read x1)
  | .node "Ozextshr" [x0, x1] => return .Ozextshr (← read x0) (← read x1)
  | .node "Osextshr" [x0, x1] => return .Osextshr (← read x0) (← read x1)
  | .node "Oshiftl" [x0, x1] => return .Oshiftl (← read x0) (← read x1)
  | .node "Oextend" [x0, x1] => return .Oextend (← read x0) (← read x1)
  | .node "Omakelong" [] => return .Omakelong
  | .node "Olowlong" [] => return .Olowlong
  | .node "Ohighlong" [] => return .Ohighlong
  | .node "Oaddl" [] => return .Oaddl
  | .node "Oaddlshift" [x0, x1] => return .Oaddlshift (← read x0) (← read x1)
  | .node "Oaddlext" [x0, x1] => return .Oaddlext (← read x0) (← read x1)
  | .node "Oaddlimm" [x0] => return .Oaddlimm (← read x0)
  | .node "Onegl" [] => return .Onegl
  | .node "Oneglshift" [x0, x1] => return .Oneglshift (← read x0) (← read x1)
  | .node "Osubl" [] => return .Osubl
  | .node "Osublshift" [x0, x1] => return .Osublshift (← read x0) (← read x1)
  | .node "Osublext" [x0, x1] => return .Osublext (← read x0) (← read x1)
  | .node "Omull" [] => return .Omull
  | .node "Omulladd" [] => return .Omulladd
  | .node "Omullsub" [] => return .Omullsub
  | .node "Omullhs" [] => return .Omullhs
  | .node "Omullhu" [] => return .Omullhu
  | .node "Odivl" [] => return .Odivl
  | .node "Odivlu" [] => return .Odivlu
  | .node "Oandl" [] => return .Oandl
  | .node "Oandlshift" [x0, x1] => return .Oandlshift (← read x0) (← read x1)
  | .node "Oandlimm" [x0] => return .Oandlimm (← read x0)
  | .node "Oorl" [] => return .Oorl
  | .node "Oorlshift" [x0, x1] => return .Oorlshift (← read x0) (← read x1)
  | .node "Oorlimm" [x0] => return .Oorlimm (← read x0)
  | .node "Oxorl" [] => return .Oxorl
  | .node "Oxorlshift" [x0, x1] => return .Oxorlshift (← read x0) (← read x1)
  | .node "Oxorlimm" [x0] => return .Oxorlimm (← read x0)
  | .node "Onotl" [] => return .Onotl
  | .node "Onotlshift" [x0, x1] => return .Onotlshift (← read x0) (← read x1)
  | .node "Obicl" [] => return .Obicl
  | .node "Obiclshift" [x0, x1] => return .Obiclshift (← read x0) (← read x1)
  | .node "Oornl" [] => return .Oornl
  | .node "Oornlshift" [x0, x1] => return .Oornlshift (← read x0) (← read x1)
  | .node "Oeqvl" [] => return .Oeqvl
  | .node "Oeqvlshift" [x0, x1] => return .Oeqvlshift (← read x0) (← read x1)
  | .node "Oshll" [] => return .Oshll
  | .node "Oshrl" [] => return .Oshrl
  | .node "Oshrlu" [] => return .Oshrlu
  | .node "Oshrlximm" [x0] => return .Oshrlximm (← read x0)
  | .node "Ozextl" [x0] => return .Ozextl (← read x0)
  | .node "Osextl" [x0] => return .Osextl (← read x0)
  | .node "Oshllzext" [x0, x1] => return .Oshllzext (← read x0) (← read x1)
  | .node "Oshllsext" [x0, x1] => return .Oshllsext (← read x0) (← read x1)
  | .node "Ozextshrl" [x0, x1] => return .Ozextshrl (← read x0) (← read x1)
  | .node "Osextshrl" [x0, x1] => return .Osextshrl (← read x0) (← read x1)
  | .node "Onegf" [] => return .Onegf
  | .node "Oabsf" [] => return .Oabsf
  | .node "Oaddf" [] => return .Oaddf
  | .node "Osubf" [] => return .Osubf
  | .node "Omulf" [] => return .Omulf
  | .node "Odivf" [] => return .Odivf
  | .node "Onegfs" [] => return .Onegfs
  | .node "Oabsfs" [] => return .Oabsfs
  | .node "Oaddfs" [] => return .Oaddfs
  | .node "Osubfs" [] => return .Osubfs
  | .node "Omulfs" [] => return .Omulfs
  | .node "Odivfs" [] => return .Odivfs
  | .node "Osingleoffloat" [] => return .Osingleoffloat
  | .node "Ofloatofsingle" [] => return .Ofloatofsingle
  | .node "Ointoffloat" [] => return .Ointoffloat
  | .node "Ointuoffloat" [] => return .Ointuoffloat
  | .node "Ofloatofint" [] => return .Ofloatofint
  | .node "Ofloatofintu" [] => return .Ofloatofintu
  | .node "Ointofsingle" [] => return .Ointofsingle
  | .node "Ointuofsingle" [] => return .Ointuofsingle
  | .node "Osingleofint" [] => return .Osingleofint
  | .node "Osingleofintu" [] => return .Osingleofintu
  | .node "Olongoffloat" [] => return .Olongoffloat
  | .node "Olonguoffloat" [] => return .Olonguoffloat
  | .node "Ofloatoflong" [] => return .Ofloatoflong
  | .node "Ofloatoflongu" [] => return .Ofloatoflongu
  | .node "Olongofsingle" [] => return .Olongofsingle
  | .node "Olonguofsingle" [] => return .Olonguofsingle
  | .node "Osingleoflong" [] => return .Osingleoflong
  | .node "Osingleoflongu" [] => return .Osingleoflongu
  | .node "Ocmp" [x0] => return .Ocmp (← read x0)
  | .node "Osel" [x0, x1] => return .Osel (← read x0) (← read x1)
  | s => throw s!"operation: {s.head}"
instance : Read Operation := ⟨operation⟩

def addressing : Sexp → Except String Addressing
  | .node "Aindexed" [x0] => return .Aindexed (← read x0)
  | .node "Aindexed2" [] => return .Aindexed2
  | .node "Aindexed2shift" [x0] => return .Aindexed2shift (← read x0)
  | .node "Aindexed2ext" [x0, x1] => return .Aindexed2ext (← read x0) (← read x1)
  | .node "Aglobal" [x0, x1] => return .Aglobal (← read x0) (← read x1)
  | .node "Ainstack" [x0] => return .Ainstack (← read x0)
  | s => throw s!"addressing: {s.head}"
instance : Read Addressing := ⟨addressing⟩

def slot : Sexp → Except String AArch64.slot
  | .node "Local" [] => return .Local
  | .node "Incoming" [] => return .Incoming
  | .node "Outgoing" [] => return .Outgoing
  | s => throw s!"slot: {s.head}"
instance : Read AArch64.slot := ⟨slot⟩

def loc : Sexp → Except String AArch64.loc
  | .node "R" [x0] => return .R (← read x0)
  | .node "S" [x0, x1, x2] => return .S (← read x0) (← read x1) (← read x2)
  | s => throw s!"loc: {s.head}"
instance : Read AArch64.loc := ⟨loc⟩

def instruction : Sexp → Except String Linear.Instruction
  | .node "Lgetstack" [x0, x1, x2, x3] => return .Lgetstack (← read x0) (← read x1) (← read x2) (← read x3)
  | .node "Lsetstack" [x0, x1, x2, x3] => return .Lsetstack (← read x0) (← read x1) (← read x2) (← read x3)
  | .node "Lop" [x0, x1, x2] => return .Lop (← read x0) (← read x1) (← read x2)
  | .node "Lload" [x0, x1, x2, x3] => return .Lload (← read x0) (← read x1) (← read x2) (← read x3)
  | .node "Lstore" [x0, x1, x2, x3] => return .Lstore (← read x0) (← read x1) (← read x2) (← read x3)
  | .node "Lcall" [x0, x1] => return .Lcall (← read x0) (← read x1)
  | .node "Ltailcall" [x0, x1] => return .Ltailcall (← read x0) (← read x1)
  | .node "Lbuiltin" [x0, x1, x2] => return .Lbuiltin (← read x0) (← read x1) (← read x2)
  | .node "Llabel" [x0] => return .Llabel (← read x0)
  | .node "Lgoto" [x0] => return .Lgoto (← read x0)
  | .node "Lcond" [x0, x1, x2] => return .Lcond (← read x0) (← read x1) (← read x2)
  | .node "Ljumptable" [x0, x1] => return .Ljumptable (← read x0) (← read x1)
  | .node "Lreturn" [] => return .Lreturn
  | s => throw s!"instruction: {s.head}"
instance : Read Linear.Instruction := ⟨instruction⟩
-- END GENERATED

def initialized : Sexp → Except String Sections.Initialized
  | .node "Uninit" [] => return .Uninit
  | .node "Init" [] => return .Init
  | .node "Init_reloc" [] => return .Init_reloc
  | s => throw s!"initialized: {s.head}"
instance : Read Sections.Initialized := ⟨initialized⟩

def sectionName : Sexp → Except String Sections.SectionName
  | .node "Section_text" [] => return .Section_text
  | .node "Section_data" [i] => return .Section_data (← read i)
  | .node "Section_small_data" [i] => return .Section_small_data (← read i)
  | .node "Section_const" [i] => return .Section_const (← read i)
  | .node "Section_small_const" [i] => return .Section_small_const (← read i)
  | .node "Section_string" [n] => return .Section_string (← read n)
  | .node "Section_literal" [n] => return .Section_literal (← read n)
  | .node "Section_jumptable" [] => return .Section_jumptable
  | .node "Section_user" [s, w, x] => return .Section_user (← read s) (← read w) (← read x)
  | s => throw s!"section: {s.head}"
instance : Read Sections.SectionName := ⟨sectionName⟩

structure Atom where
  name : String
  static : Bool
  align : Option Nat
  sections : List Sections.SectionName
  inlineDef : Bool
  literal : Bool
  relocatable : Bool
  /-- Whether the symbol is a multiple of 2, 4, 8 and 16. -/
  aligned : List Bool

structure Unit where
  argv : List String := []
  falign : Option Nat := none
  common : Bool := true
  atoms : PTree.t Atom := PTree.empty Atom
  prog : Linear.program

def item (u : Unit) : Sexp → Except String Unit
  | .node "options" [argv, a] => return { u with argv := ← read argv, falign := ← read a }
  | .node "common" [b] => return { u with common := ← read b }
  | .node "atom" [id, name, static, align, secs, inl, lit, rel, al] => do
    let a : Atom := ⟨← read name, ← read static, ← read align, ← read secs, ← read inl,
      ← read lit, ← read rel, ← read al⟩
    return { u with atoms := PTree.set (← read id) a u.atoms }
  | .node "external" [id, ef] => do
    return { u with prog := { u.prog with
      prog_defs := (← read id, .Gfun (.External (← read ef))) :: u.prog.prog_defs } }
  | .node "function" [id, sg, sz, code] => do
    let f : Linear.Function := ⟨← read sg, ← read sz, ← read code⟩
    return { u with prog := { u.prog with
      prog_defs := (← read id, .Gfun (.Internal f)) :: u.prog.prog_defs } }
  | .node "variable" [id, init, ro, vol] => do
    return { u with prog := { u.prog with
      prog_defs := (← read id, .Gvar ⟨(), ← read init, ← read ro, ← read vol⟩) :: u.prog.prog_defs } }
  | .node "program" [pub, main] => do
    return { u with prog := ⟨u.prog.prog_defs.reverse, ← read pub, ← read main⟩ }
  | s => throw s!"item: {s.head}"

def config (abi : Archi.AbiKind) (u : Unit) : PrintAsmaux.Config where
  atomTable id := match PTree.get id u.atoms with
    | some a => a.name
    | none => "$" ++ toString id.toNat
  atom_is_static id := (PTree.get id u.atoms).any (·.static)
  atom_alignof id := (PTree.get id u.atoms).bind (·.align)
  atom_is_iso_inline_definition id := (PTree.get id u.atoms).any (·.inlineDef)
  atom_literal id := if (PTree.get id u.atoms).any (·.literal) then .String_literal else .No_literal
  fun_sections id := match (PTree.get id u.atoms).map (·.sections) with
    | some [a, b, c] => some (a, b, c)
    | _ => none
  var_section id := match (PTree.get id u.atoms).map (·.sections) with
    | some [s] => some s
    | _ => none
  option_fcommon := u.common
  option_falignfunctions := u.falign
  asm_supports_cfi := abi == .AAPCS64
  argv := u.argv

def symbols (u : Unit) : Asmgen.Symbols where
  alignment id := ((PTree.get id u.atoms).bind (·.align)).getD 8
  relocatable id := (PTree.get id u.atoms).any (·.relocatable)
  aligned id sz := match PTree.get id u.atoms with
    | none => false
    | some a => match sz with
      | 1 => a.align.isSome
      | 2 => a.aligned[0]!
      | 4 => a.aligned[1]!
      | 8 => a.aligned[2]!
      | 16 => a.aligned[3]!
      | _ => false

def showError : Errmsg → String := fun m => String.join (m.map fun
  | .MSG s => s
  | .CTX i => s!" {i.toNat}"
  | .POS i => s!" {i.toNat}")

def load (text : String) : Except String Unit := do
  let mut u : Unit := { prog := ⟨[], [], Pos.xH⟩ }
  for s in ← parse (tokens text) do u ← item u s
  return u

/-- What the proof of the expansion says about a program. -/
def coverage (abi : Archi.AbiKind) (text : String) : Except String String := do
  let u ← load text
  match LinearBackend.compile abi (symbols u) u.prog, Stacking.transf_program (abi := ⟨abi⟩) u.prog with
  | .ok p, .ok mp =>
    let missing := p.prog_defs.flatMap fun
      | (_, .Gfun (.Internal f)) => f.fn_code.filterMap fun
        | .Pbuiltin ef _ _ => if Expand.coveredExternal ef then none else some <| match ef with
          | .EF_builtin name _ | .EF_external name _ | .EF_runtime name _ => name
          | .EF_vload _ => "volatile load"
          | .EF_vstore _ => "volatile store"
          | .EF_memcpy .. => "memcpy"
          | _ => "other"
        | _ => none
      | _ => []
    if !missing.isEmpty then return s!"not covered: {", ".intercalate missing.eraseDups}"
    let need := ((PTree.get mp.prog_main (Expand.stackNeed abi mp)).getD 0 + 15) / 16 * 16 + Expanded.libraryStack
    match ExpandedBackend.compile abi (symbols u) u.prog,
      ExpandedBackend.compileBounded abi (symbols u) need u.prog with
    | .error e, _ => throw (showError e)
    | .ok _, .error _ => return "covered, no static stack bound"
    | .ok _, .ok _ => return s!"covered, {need} bytes of stack"
  | .error e, _ | _, .error e => throw (showError e)

/-- First address of the bytes that a store writes. -/
def storeAddress (i : Machine.Inst) (s : Machine.MState) : Option Machine.Address :=
  match i with
  | .pair idx false imm _ n _ => some (Machine.indexed idx (s.rsp n) (imm.signExtend 64 <<< 3)).1
  | .memImm a imm n _ => if a.isLoad then none else some (s.rsp n + imm.setWidth 64 <<< a.scale)
  | .memIdx a idx imm n _ => if a.isLoad then none else some (Machine.indexed idx (s.rsp n) (imm.signExtend 64)).1
  | .memReg a m ext scaled n _ =>
    if a.isLoad then none else some (s.rsp n + Machine.extendReg ext (if scaled then a.scale else 0) (s.r m))
  | _ => none

def externalName : ExternalFunction → String
  | .EF_external name _ | .EF_builtin name _ | .EF_runtime name _ => name
  | .EF_malloc => "malloc"
  | .EF_free => "free"
  | _ => "?"

/-- Exit status after at most `fuel` steps. The steps are those of
    `Machine.advance`; the memory after a store is tabulated, as reading
    through a closure for each store of a run would be slow. -/
def runWords (fuel : Nat) (r : Machine.Loading) : String := Id.run do
  let entries : Std.HashMap Machine.Address ExternalFunction := .ofList r.entries
  let initial := r.start.mem
  let mut written : Lean.PersistentHashMap Nat (BitVec 8) := {}
  let mut s := r.start
  for n in List.range fuel do
    if s.pc = 0 then return s!"returns {((s.x 0).setWidth 32).toInt} after {n} steps"
    if let some ef := entries.get? s.pc then
      return s!"calls {externalName ef} after {n} steps"
    let store := (Machine.decode (Machine.fetch s)).bind (storeAddress · s)
    match Machine.advance s with
    | some s' =>
      if let some a := store then
        for k in List.range 16 do
          let x := a + BitVec.ofNat 64 k
          written := written.insert x.toNat (s'.mem x)
        let table := written
        s := { s' with mem := fun x => (table.find? x.toNat).getD (initial x) }
      else s := s'
    | none => return s!"stuck at {s.pc} after {n} steps"
  return s!"still running after {fuel} steps"

/-- Load the words of a program with the verified loader. Without a
    static bound it gets 64 megabytes of stack. -/
def loadProgram (abi : Archi.AbiKind) (text : String) : Except String (Except String (String × Machine.Loading)) := do
  let u ← load text
  let .ok mp := Stacking.transf_program (abi := ⟨abi⟩) u.prog | throw "Stacking failed"
  let need := ((PTree.get mp.prog_main (Expand.stackNeed abi mp)).getD 0 + 15) / 16 * 16 + Expanded.libraryStack
  let mut size := need
  let mut bound := ""
  let p ← match ExpandedBackend.compileBounded abi (symbols u) size u.prog with
    | .ok p => pure p
    | .error _ =>
      size := 1 <<< 26
      bound := ", no static stack bound"
      match ExpandedBackend.compile abi (symbols u) u.prog with
      | .error _ => return .error "the expansion is not covered"
      | .ok p => pure p
  let ge := LCC.Genv.globalenv p
  match Machine.load p (symbols u).alignment 0x400000 size.toNat with
  | none =>
    let mut why := []
    for (_, f) in Machine.functions ge do
      let c := f.fn_code
      if !Machine.carryOk c || Machine.needsCarry c then why := "carry flag" :: why
      if !c.all Machine.keepsStack then why := "stack pointer" :: why
      for i in c do
        if let .Pbuiltin ef .. := i then
          if !(ef matches .EF_debug ..) then why := "annotation or inline assembly" :: why
    return .error s!"not loaded: {", ".intercalate why.eraseDups}{bound}"
  | some r => return .ok (s!"loaded{bound}", r)

/-- Does the verified loader accept a program, and what does it then do? -/
def loadWords (abi : Archi.AbiKind) (text : String) : Except String String := do
  match ← loadProgram abi text with
  | .error e => return e
  | .ok (how, r) => return s!"{how}; {runWords 20000 r}"

/-- The memory that the loader leaves, from its first address to the end of
    the variables, and a description of the first state. The stack is empty. -/
def image (abi : Archi.AbiKind) (text : String) : Except String (Except String (String × ByteArray)) := do
  match ← loadProgram abi text with
  | .error e => return .error e
  | .ok (_, r) =>
    let top := r.start.sp.toNat
    let calls := r.entries.map fun (a, ef) => s!"call {a.toNat} {externalName ef}\n"
    let mut bytes := ByteArray.empty
    let mut zeros := 0
    for k in List.range (r.limit - r.lo) do
      let v := (r.start.mem (BitVec.ofNat 64 (r.lo + k))).toNat.toUInt8
      if v = 0 then zeros := zeros + 1 else
        for _ in List.range zeros do bytes := bytes.push 0
        zeros := 0
        bytes := bytes.push v
    return .ok (s!"at {r.lo}\npc {r.start.pc.toNat}\nsp {top}\n{String.join calls}", bytes)

def compile (abi : Archi.AbiKind) (text : String) : Except String String := do
  let u ← load text
  match LinearBackend.compile abi (symbols u) u.prog with
  | .error e => throw (showError e)
  | .ok p => match PrintAsm.emit ⟨abi, config abi u⟩ p with
    | .error e => throw (showError e)
    | .ok s => return s

/-- Machine words for given addresses of symbols and floating-point constants.
    Instructions that have no words are replaced by a mark, and named. -/
def words (abi : Archi.AbiKind) (text addresses : String) : Except String (String × List String) := do
  let u ← load text
  let t : TargetPrinter.Target := ⟨abi, config abi u⟩
  let mut names : Std.HashMap String Nat := {}
  let mut constants : Std.HashMap (Bool × Nat) Nat := {}
  for l in addresses.splitOn "\n" do
    match l.splitOn " " with
    | ["symbol", s, a] => names := names.insert s a.toNat!
    | [k, s, a] => constants := constants.insert (k == "double", s.toNat!) a.toNat!
    | _ => pure ()
  let p ← match LinearBackend.compile abi (symbols u) u.prog with
    | .error e => throw (showError e)
    | .ok p => match Expand.expand_program abi p with
      | .error e => throw (showError e)
      | .ok p => pure p
  let mut out := ""
  let mut bad := []
  for (id, d) in p.prog_defs do
    if let .Gfun (.Internal f) := d then
      if t.cfg.atom_is_iso_inline_definition id then continue
      let name := TargetPrinter.symbol t id
      let some base := names.get? name | throw s!"no address for {name}"
      let e : Machine.Env :=
        { code := f.fn_code, base := BitVec.ofNat 64 base
          symbol := fun id => (names.get? (TargetPrinter.symbol t id)).map (BitVec.ofNat 64)
          literal := fun dbl bits => (constants.get? (dbl, bits.toNat)).map (BitVec.ofNat 64) }
      let mut pc := base
      out := out ++ s!"{name} {base}"
      for i in f.fn_code do
        let n := Expand.byteSize i
        match Machine.lower e (BitVec.ofNat 64 pc) i with
        | some l =>
          if 4 * l.length ≠ n then throw s!"{name}: wrong size at {pc}"
          for w in l do out := out ++ s!" {w.encode.toNat}"
        | none =>
          let text := match (TargetPrinter.instruction t i).run {} with
            | .ok (s, _) => s
            | .error _ => "?"
          bad := s!"{name}: no machine code for{text}" :: bad
          for _ in List.range (n / 4) do out := out ++ " -"
        pc := pc + n
      out := out ++ "\n"
  return (out, bad.reverse)

end LCC.AArch64.Dump

partial def writeWords (abi : LCC.AArch64.Archi.AbiKind) (args : List String) (bad : UInt32) : IO UInt32 := do
  match args with
  | dump :: addresses :: out :: rest =>
    match LCC.AArch64.Dump.words abi (← IO.FS.readFile dump) (← IO.FS.readFile addresses) with
    | .ok (s, marks) =>
      for m in marks do IO.println s!"{(System.FilePath.mk dump).fileStem.getD dump}: {m}"
      IO.FS.writeFile out s; writeWords abi rest bad
    | .error e => IO.eprintln s!"{dump}: {e}"; writeWords abi rest 1
  | _ => return bad

partial def writeImages (abi : LCC.AArch64.Archi.AbiKind) (args : List String) (bad : UInt32) : IO UInt32 := do
  match args with
  | dump :: out :: rest =>
    let name := (System.FilePath.mk dump).fileStem.getD dump
    match LCC.AArch64.Dump.image abi (← IO.FS.readFile dump) with
    | .ok (.ok (state, bytes)) =>
      IO.FS.writeBinFile (out ++ ".bin") bytes; IO.FS.writeFile out state; writeImages abi rest bad
    | .ok (.error e) => IO.println s!"{name}: {e}"; writeImages abi rest bad
    | .error e => IO.eprintln s!"{name}: {e}"; writeImages abi rest 1
  | _ => return bad

partial def run (abi : LCC.AArch64.Archi.AbiKind) (args : List String) (bad : UInt32) : IO UInt32 := do
  match args with
  | dump :: out :: rest =>
    match LCC.AArch64.Dump.compile abi (← IO.FS.readFile dump) with
    | .ok s => IO.FS.writeFile out s; run abi rest bad
    | .error e => IO.eprintln s!"{dump}: {e}"; run abi rest 1
  | _ => return bad

def report (what : LCC.AArch64.Archi.AbiKind → String → Except String String) (abi : LCC.AArch64.Archi.AbiKind) (dumps : List String) : IO UInt32 := do
  for dump in dumps do
    let text ← IO.FS.readFile dump
    IO.println s!"{(System.FilePath.mk dump).fileStem.getD dump}: {match what abi text with
      | .ok s => s
      | .error e => "error: " ++ e}"
    (← IO.getStdout).flush
  return 0

def main : List String → IO UInt32
  | "coverage" :: "linux" :: args => report LCC.AArch64.Dump.coverage .AAPCS64 args
  | "coverage" :: "macos" :: args => report LCC.AArch64.Dump.coverage .Apple args
  | "load" :: "linux" :: args => report LCC.AArch64.Dump.loadWords .AAPCS64 args
  | "load" :: "macos" :: args => report LCC.AArch64.Dump.loadWords .Apple args
  | "image" :: "linux" :: args => writeImages .AAPCS64 args 0
  | "image" :: "macos" :: args => writeImages .Apple args 0
  | "words" :: "linux" :: args => writeWords .AAPCS64 args 0
  | "words" :: "macos" :: args => writeWords .Apple args 0
  | "linux" :: args => run .AAPCS64 args 0
  | "macos" :: args => run .Apple args 0
  | _ => do IO.eprintln "usage: [image] linux|macos DUMP OUT ..., coverage|load linux|macos DUMP ... or words linux|macos DUMP ADDRESSES OUT ..."; return 2
