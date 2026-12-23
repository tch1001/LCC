/- Which x86-64 definitions can the meaning of the AArch64 theorems depend on?
   Starting from the statements, follow every definition (theorem proofs are
   irrelevant to the meaning and are skipped) and list the constants that
   live in modules for the x86-64 instantiation. The shared Values, Memory
   and Events libraries read the data model from LCC.X86.Archi, which agrees
   with AArch64. Everything else must be on the list below.
   Run with lake env lean tests/AArch64Boundary.lean -/
import LCC.AArch64.LtlBackend
import Lean.Elab.Command

open Lean Elab Command

private partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: todo =>
    if seen.contains n then closure env todo seen else
    match env.find? n with
    | none => closure env todo seen
    | some c =>
      let used := c.type.getUsedConstants ++ match c with
        | .defnInfo d => d.value.getUsedConstants
        | .opaqueInfo d => d.value.getUsedConstants
        | .inductInfo d => d.ctors.toArray
        | .ctorInfo d => #[d.induct]
        | .recInfo d => d.all.toArray
        | _ => #[]
      closure env (used.toList ++ todo) (seen.insert n)

private def foreign (m : Name) : Bool :=
  (`LCC.X86).isPrefixOf m || (`LCC.Backend).isPrefixOf m || (`LCC.Cfrontend).isPrefixOf m

private def shared : List Name := [`LCC.Backend.Kildall, `LCC.Backend.Registers]

private def leaks (names : List Name) : CoreM (List Name) := do
  let env ← getEnv
  let mut out := []
  for n in (closure env names {}).toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if foreign m && !shared.contains m then out := n :: out
  return out.mergeSort (·.toString < ·.toString)

/-- The data model of LCC.X86.Archi, equal for the two targets. -/
private def dataModel : List Name :=
  [`LCC.Archi.ptr64, `LCC.Archi.big_endian, `LCC.Archi.align_int64, `LCC.Archi.align_float64]

/-- The x86-64 default NaNs are mentioned in branches that are never taken,
    as shown at the end of this file. -/
private def unused : List Name :=
  [`LCC.Archi.choose_nan_64, `LCC.Archi.choose_nan_64.match_1, `LCC.Archi.default_nan_64,
   `LCC.Archi.default_nan_32, `LCC.Pos.iterXO, `LCC.Pos.iterXO._f, `LCC.Pos.iterXO.match_1]

private def headlines : List Name :=
  [`LCC.AArch64.LtlBackend.compile_backward, `LCC.AArch64.LtlBackend.separate_correct]

run_cmd liftCoreM do
  let found ← leaks headlines
  for n in found do
    unless dataModel.contains n || unused.contains n do
      throwError "x86-64 definition {n} is reachable from the AArch64 statements"

example : LCC.Archi.ptr64 = LCC.AArch64.Archi.ptr64 ∧
    LCC.Archi.big_endian = LCC.AArch64.Archi.big_endian ∧
    LCC.Archi.align_int64 = LCC.AArch64.Archi.align_int64 ∧
    LCC.Archi.align_float64 = LCC.AArch64.Archi.align_float64 := ⟨rfl, rfl, rfl, rfl⟩

namespace LCC
open Flocq BinaryFloat

/- Negation and absolute value use the default NaN only as the image of a
   non-NaN operand, which Bopp and Babs never ask for. -/
example (d : { x : Float // x.is_nan = true }) (x : Float) :
    Float.neg x = Bopp (fun f => match f with
      | .B754_nan s p h => ⟨.B754_nan (!s) p h, rfl⟩ | _ => d) x := by cases x <;> rfl
example (d : { x : Float // x.is_nan = true }) (x : Float) :
    Float.abs x = Babs (fun f => match f with
      | .B754_nan _ p h => ⟨.B754_nan false p h, rfl⟩ | _ => d) x := by cases x <;> rfl
example (d : { x : Float32' // x.is_nan = true }) (x : Float32') :
    Float32'.neg x = Bopp (fun f => match f with
      | .B754_nan s p h => ⟨.B754_nan (!s) p h, rfl⟩ | _ => d) x := by cases x <;> rfl
example (d : { x : Float32' // x.is_nan = true }) (x : Float32') :
    Float32'.abs x = Babs (fun f => match f with
      | .B754_nan _ p h => ⟨.B754_nan false p h, rfl⟩ | _ => d) x := by cases x <;> rfl

/- The x86-64 square root is in the shared builtin table, whose entry the
   target replaces. -/
example : AArch64.builtin_function_sem .BI_fsqrt =
    mkbuiltin_n1t .Tfloat .Xfloat AArch64.FP64.sqrt := rfl

end LCC
