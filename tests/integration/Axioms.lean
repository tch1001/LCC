import Lean
import LCC

/-!
Check the declarations actually elaborated by Lean. Unlike a search for
theorem names in text, this includes generated and private declarations.
The caller selects the modules by comparing the tree against the parity tag.
Requiring each module to occur in the root closure also catches missed imports.
-/

#print axioms LCC.Cparser.Parser.parser_safe
#print axioms LCC.Cparser.Parser.parser_complete
#print axioms LCC.Cparser.Parser.translation_unit_file_correct
#print axioms LCC.Cparser.Parser.translation_unit_file_complete

open Lean

run_cmd do
  let env ← getEnv
  let some names ← IO.getEnv "LCC_AUDIT_MODULES"
    | throwError "use tools/check-post-parity.sh to supply LCC_AUDIT_MODULES"
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  for name in names.splitOn " " do
    let some idx := env.getModuleIdx? name.toName
      | throwError "missing from the LCC import closure: {name}"
    let some data := env.header.moduleData[idx.toNat]?
      | throwError "missing module data for {name}"
    for decl in data.constants do
      let axs ← collectAxioms decl.name
      for ax in axs do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name}: {decl.name} depends on {ax}"
      -- Lean emits _unsafe_rec code generators even for structurally recursive defs.
      if (decl.isPartial || decl.isUnsafe) && (Lean.Compiler.isUnsafeRecName? decl.name).isNone then
        throwError "{name}: unsupported declaration {decl.name}"
      if decl.isTheorem then proofs := proofs + 1
      total := total + 1
  if proofs == 0 then throwError "no theorems inspected"
  logInfo m!"Checked {total} declarations ({proofs} theorem declarations, including generated ones)"
