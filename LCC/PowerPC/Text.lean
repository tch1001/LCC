/-
  Pack independently callable PowerPC Cminor leaves into a contiguous
  text section. Functions in this subset require no relocations. External
  declarations have no bodies and no accepted function can call them.
-/
import LCC.PowerPC.Backendproof

namespace LCC.PowerPC.Text

abbrev Def := Ident × Globdef Cminor.fundef Unit

structure Symbol where
  start : Nat
  size : Nat
  mode : Backend.Mode

structure Section (c : Config) where
  bytes : List Byte
  symbols : PTree.t Symbol

def body (c : Config) (bytes : List Byte) (s : Symbol) : Backend.Image c :=
  ⟨s.mode, (bytes.drop s.start).take s.size⟩

def build (c : Config) (base : Nat) : List Def → Option (Section c)
  | [] => some ⟨[],PTree.empty _⟩
  | (_, .Gvar _) :: _ => none
  | (_, .Gfun (.External _)) :: ds => build c base ds
  | (id, .Gfun (.Internal f)) :: ds => do
    let image ← Backend.compile c f
    let tail ← build c (base + image.bytes.length) ds
    let sym := Symbol.mk base image.bytes.length image.mode
    return ⟨image.bytes ++ tail.bytes, PTree.set id sym tail.symbols⟩

/-- No duplicate symbols, data definitions or sections exceeding the
    32-bit address space. -/
def compile (c : Config) (p : Cminor.program) : Option (Section c) :=
  if (prog_defs_names p).Nodup then do
    let sec ← build c 0 p.prog_defs
    if sec.bytes.length ≤ 2 ^ 32 then some sec else none
  else none

def lookup {c : Config} (sec : Section c) (id : Ident) : Option (Backend.Image c) :=
  (PTree.get id sec.symbols).map (body c sec.bytes)

def invoke {c : Config} (sec : Section c) (id : Ident) (e : Backend.Entry c)
    (m : Target.Memory c.target) : Option (Val × Target.Memory c.target) :=
  (lookup sec id).bind fun image => Backend.run image e m

/-- The same name resolution used by the Cminor initial-state rule. -/
def resolve (p : Cminor.program) (id : Ident) : Option Cminor.Function := do
  let ge := Genv.globalenv p
  let b ← Genv.find_symbol ge id
  let .Internal f ← Genv.find_funct_ptr ge b | none
  some f

end LCC.PowerPC.Text
