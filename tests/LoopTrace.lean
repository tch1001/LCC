import LCC.Driver.Integration.Expanded
import LCC.X86.Binary.LoopTrace
import LCC.X86.Binary.Pipeline

open LCC Binary

namespace TraceTest

#print axioms LoopTrace.Layout.site
#print axioms LoopTrace.Layout.body
#print axioms LoopTrace.Path.sites
#print axioms LoopTrace.run_sound
#print axioms LoopTrace.observe_sound
#print axioms LoopTrace.Observed.terminates
#print axioms LoopTrace.Observed.result

def fuel : Nat := 4096

def compile (path : String) : IO (Asm.program × (Ident → String) × String) := do
  let source ← IO.FS.readFile path
  let .ok (tr,_) := Driver.FrontendHook.run {} path source
    | throw (IO.userError s!"{path} frontend failed")
  let some p := Integration.compileExpanded {} tr fuel
    | throw (IO.userError s!"{path} checked expansion failed")
  let atoms := tr.c2cState.atoms
  let cfg := Pipeline.printerConfig (Pipeline.withExpanderAtoms atoms) {} tr.c2cState.decl_atom
  return (p, names atoms, PrintAsm.renderProgram cfg p)

def damage (b : ByteArray) (off : Nat) := b.set! off (b[off]! + 1)

def pair (path : String) (u : Input) (expectLoop : Bool) : IO Unit := do
  unless validate u.name u.program u.obj u.exe do
    throw (IO.userError s!"{path} ELF validation failed")
  let some s := locate u u.program.prog_main | throw (IO.userError "no main symbol")
  let some (pcs,n) := LoopTrace.observe fuel u
    | throw (IO.userError s!"{path} trace failed")
  let direct := AsmexpandProof.start u.program >>= AsmexpandProof.targetRun u.program fuel
  unless direct == some n && pcs.head? == some 0 && pcs.getLast? == some (s.val.exe.size - 1) do
    throw (IO.userError s!"{path} trace disagrees with actual run or symbol extent")
  let backwards := (pcs.zip pcs.tail).any fun (a,b) => decide (b ≤ a)
  unless backwards == expectLoop do throw (IO.userError s!"{path} unexpected control flow")
  if (LoopTrace.observe (pcs.length - 1) u).isSome then
    throw (IO.userError s!"{path} accepted exhausted fuel")
  let brokenObj := {u with obj := damage u.obj (s.val.obj.off u.obj)}
  let brokenExe := {u with exe := damage u.exe (s.val.exe.off u.exe + s.val.exe.size - 1)}
  if (LoopTrace.observe fuel brokenObj).isSome || (LoopTrace.observe fuel brokenExe).isSome then
    throw (IO.userError s!"{path} accepted corrupt instruction bytes")
  IO.println s!"{path} traced {pcs.length} instructions in {s.val.exe.size} bytes, result {n.toNat}"

end TraceTest

def main (args : List String) : IO Unit := do
  let mode :: work :: paths := args | throw (IO.userError "run tests/loop-trace.sh")
  for path in paths, i in [:paths.length] do
    let (p,name,assembly) ← TraceTest.compile path
    let stem := s!"{work}/{i}"
    match mode with
    | "emit" => IO.FS.writeFile (stem ++ ".s") assembly
    | "check" =>
      let obj ← IO.FS.readBinFile (stem ++ ".o")
      for kind in ["pie","no-pie"] do
        let exe ← IO.FS.readBinFile (stem ++ "." ++ kind)
        TraceTest.pair (path ++ " " ++ kind) ⟨name,p,obj,exe⟩ (i ≥ 2)
    | _ => throw (IO.userError "run tests/loop-trace.sh")
