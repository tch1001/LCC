import LCC.X86.Binary.Elf

open LCC.Binary LCC.Binary.Elf

#print axioms lookup_sound
#print axioms SymbolAt.unique
#print axioms SymbolAt.get
#print axioms mapped_iff

private def require (p : Bool) (why : String) : IO Unit := do
  unless p do throw (IO.userError why)

def main (args : List String) : IO Unit := do
  let [o, e] := args | throw (IO.userError "expected object and executable")
  let obj ← IO.FS.readBinFile o
  let exe ← IO.FS.readBinFile e
  require (decide (Header obj false)) "ET_REL"
  require (decide (Header exe true)) "ET_EXEC or ET_DYN"
  require (!decide (Header (obj.set! 5 2) false)) "accepted wrong byte order"
  require (!decide (Header (exe.extract 0 100) true)) "accepted truncated section headers"
  require ((lookup obj false true "mai").isNone) "accepted prefix"
  require ((lookup obj false false "main").isNone) "accepted wrong binding"
  let some a := lookup obj false true "main" | throw (IO.userError "object symbol")
  let some b := lookup exe true true "main" | throw (IO.userError "linked symbol")
  require (mapped exe b) "PT_LOAD"
  let pos := word exe 40 8 + 64 * b.sec + 24
  let damaged := exe.set! pos (exe[pos]! + 1)
  require (!mapped damaged b) "wrong section offset for load address"
  let pos := (sh obj (sh obj a.table).link).off + a.nameOff
  require ((lookup (obj.set! pos 0) false true "main").isNone) "damaged symbol name"
  require (a.bytes obj == b.bytes exe) "linker changed unrelocated bytes"
  IO.println s!"ELF symbol and load checks passed, main has {b.size} bytes"
