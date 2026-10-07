#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
lake="${LAKE:-$HOME/.elan/bin/lake}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

command -v "$lake" >/dev/null 2>&1
command -v flock >/dev/null 2>&1

cat > "$work/AllocationRejection.lean" <<'EOF'
import LCC.Driver.PipelineTest

open LCC

namespace AllocationRejection

instance : SimplExpr.FreshIdentOracle := Pipeline.freshIdentOracle PipelineTest.atoms

def invalidCandidate (function : RTL.Function) : LTL.Function :=
  { fn_sig := { function.fn_sig with
      sig_args := function.fn_sig.sig_args ++ [function.fn_sig.sig_res] }
    fn_stacksize := function.fn_stacksize
    fn_code := PTree.empty _
    fn_entrypoint := function.fn_entrypoint }

def requireError (label : String) (result : Res value) : IO Errmsg :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: invalid allocation was accepted")
  | .error message => pure message

def run : IO Unit := do
  let program ← match PipelineTest.program with
    | .ok program => pure program
    | .error message => throw (IO.userError s!"fixture construction failed: {repr message}")
  let flags := Clflags.defaultFlags
  let atoms := PipelineTest.atoms
  let declarationAtoms := C2C.emptyAtoms
  letI : CompilerOptions := Clflags.compilerOptions flags
  letI : SelectOp.SymbolRelocationOracle :=
    ⟨Pipeline.symbolIsRelocatable {} declarationAtoms⟩
  letI : Selection.IfConversionHeuristic :=
    Backend.Selectionaux.mkIfConversionHeuristic
      { option_fifconversion := flags.option_fifconversion
        option_Obranchless := flags.option_Obranchless }
  letI : Inlining.InliningOracle :=
    Inliningaux.mkInliningOracle { flags, atoms := declarationAtoms }
  letI : SplitLong.HelperFunctions := (SplitLong.mkHelperFunctions atoms).1
  match Compiler.transf_c_program program with
  | .ok _ => pure ()
  | .error message => throw (IO.userError s!"ordinary allocator control failed: {repr message}")
  let pureResult := Id.run do
    letI : Allocation.RegallocOracle := ⟨fun function => .ok (invalidCandidate function)⟩
    return Compiler.transf_c_program program
  let pureError ← requireError "pure compiler" pureResult
  let observations ← IO.mkRef ([] : List (Ident × Errmsg))
  let config : CompilerProfile.Config :=
    { CompilerProfile.Config.silent with
      clockMs := pure 0
      allocationOracle := some (fun name function => do
        let environment ← match RTLtyping.type_function function with
          | .ok environment => pure environment
          | .error message => throw (IO.userError s!"oracle input typing failed: {repr message}")
        let candidate := invalidCandidate function
        let checkerError ← requireError "direct allocation checker"
          (Allocation.check_function function candidate environment)
        observations.modify (· ++ [(name, checkerError)])
        pure (.ok candidate)) }
  let profiled ← CompilerProfile.transf_c_program config program
  let profiledError ← requireError "effectful compiler" profiled.outcome
  let observed ← observations.get
  let (name, checkerError) ← match observed with
    | [observation] => pure observation
    | _ => throw (IO.userError s!"expected one effectful oracle call, got {observed.length}")
  if name ≠ PipelineTest.mainIdent then
    throw (IO.userError "effectful oracle did not receive the return-42 main")
  let expected := .MSG "In function " :: .CTX name :: .MSG ": " :: checkerError
  if pureError ≠ expected then
    throw (IO.userError s!"pure compiler did not propagate the checker error: {repr pureError}")
  if profiledError ≠ pureError then
    throw (IO.userError s!"effectful and pure errors differ: {repr profiledError}")
  if profiled.events.map CompilerTrace.Event.stage ≠
      CompilerTrace.successfulHookOrder.take 11 then
    throw (IO.userError "effectful trace did not stop at the pre-allocation RTL hook")
  IO.println s!"allocation checker rejected both oracle paths: {repr pureError}"

end AllocationRejection

def main : IO Unit := AllocationRejection.run
EOF

(
  cd "$root"
  flock -x 9
  "$lake" build LCC.Driver.PipelineTest LCC.Driver.CompilerProfile
  "$lake" env lean -DwarningAsError=true --run "$work/AllocationRejection.lean"
) 9>/tmp/lcc-wave134-build.lock

printf '%s\n' 'allocation rejection checks passed'
