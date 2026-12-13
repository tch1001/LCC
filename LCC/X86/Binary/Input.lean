/- Shared program and symbol inputs for AMD64 artifact validation. -/
import LCC.X86.Binary.Encoding

namespace LCC.Binary
open Asm Elf

structure Input where
  name : Ident → String
  program : Asm.program
  obj : ByteArray
  exe : ByteArray

structure Location where
  obj : Symbol
  exe : Symbol
deriving Repr, DecidableEq

def Input.exported (u : Input) (id : Ident) : Bool :=
  decide (id ∈ u.program.prog_public)

abbrev Def := Ident × Globdef Asm.fundef Unit

/-- The frontend also retains unused external declarations. A transfer
    must target an internal definition with checked bytes. -/
def internal : Def → Bool
  | (_, .Gfun (.Internal _)) => true
  | _ => false

def definedIds (p : Asm.program) : List Ident :=
  (p.prog_defs.filter internal).map Prod.fst

def Located (u : Input) (id : Ident) (s : Location) : Prop :=
  id ∈ definedIds u.program ∧
  SymbolAt u.obj false (u.exported id) (u.name id) s.obj ∧
  SymbolAt u.exe true (u.exported id) (u.name id) s.exe ∧ Mapped u.exe s.exe

theorem Located.unique {u : Input} {id : Ident} {a b : Location}
    (ha : Located u id a) (hb : Located u id b) : a = b := by
  have h₁ := ha.2.1.unique hb.2.1
  have h₂ := ha.2.2.1.unique hb.2.2.1
  cases a; cases b
  simp_all only

def locate (u : Input) (id : Ident) : Option {s // Located u id s} :=
  if hm : id ∈ definedIds u.program then
    match ho : lookup u.obj false (u.exported id) (u.name id),
          he : lookup u.exe true (u.exported id) (u.name id) with
    | some a, some b =>
      if h : mapped u.exe b then
        some ⟨⟨a,b⟩, hm, lookup_sound ho, lookup_sound he, mapped_iff.mp h⟩
      else none
    | _, _ => none
  else none

end LCC.Binary
