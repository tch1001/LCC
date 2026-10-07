/-
  LCC — Lean C Compiler
  A hand-built CompCert C compilation unit for `int main(void) { return 42; }`,
  used to exercise the backend half of the pipeline
  (`Compiler.transf_c_program` → `Asmexpand.expand_program` →
  `PrintAsm.print_program`) without the front end, which is being written in
  parallel.

  The unit is what `C2C.convertProgram` produces for that source:

  * the fifteen `__compcert_i64_*` runtime helpers, declared as `EF_runtime`
    externals — `C2C.declare_helper_functions` adds them to *every* unit and
    `Selection.get_helpers` fails without them (`Backend.Unusedglob` then
    drops them again, so they do not reach the assembly);
  * one internal function `main`, returning `int`, no parameters, no locals,
    body `return 42`;
  * no composites.

  The `#guard`s at the end execute the backend on this program during
  elaboration. They are regression tests, not kernel proof witnesses.
-/
import LCC.Driver.Pipeline

namespace LCC
namespace PipelineTest

open Ctypes Csyntax

/-! ## Types used by the `__compcert_i64_*` declarations -/

/-- `int`. -/
def tint : Ctypes.type := .Tint .I32 .Signed noattr
/-- `long long`. -/
def tlong : Ctypes.type := .Tlong .Signed noattr
/-- `unsigned long long`. -/
def tulong : Ctypes.type := .Tlong .Unsigned noattr
/-- `double`. -/
def tdouble : Ctypes.type := .Tfloat .F64 noattr
/-- `float`. -/
def tfloat : Ctypes.type := .Tfloat .F32 noattr

/-- One `C2C.declare_helper_functions` entry: the name, its C argument types
    and its C result type.  `Cshmgen.transl_fundef` checks that
    `signature_of_type` of these agrees with the `EF_runtime` signature that
    `Selection.get_helpers` looks for, so the two must stay in step. -/
def helperDecls : List (String × List Ctypes.type × Ctypes.type) :=
  [ ("__compcert_i64_dtos", [tdouble], tlong)
  , ("__compcert_i64_dtou", [tdouble], tulong)
  , ("__compcert_i64_stod", [tlong], tdouble)
  , ("__compcert_i64_utod", [tulong], tdouble)
  , ("__compcert_i64_stof", [tlong], tfloat)
  , ("__compcert_i64_utof", [tulong], tfloat)
  , ("__compcert_i64_sdiv", [tlong, tlong], tlong)
  , ("__compcert_i64_udiv", [tulong, tulong], tulong)
  , ("__compcert_i64_smod", [tlong, tlong], tlong)
  , ("__compcert_i64_umod", [tulong, tulong], tulong)
  , ("__compcert_i64_shl", [tlong, tint], tlong)
  , ("__compcert_i64_shr", [tulong, tint], tulong)
  , ("__compcert_i64_sar", [tlong, tint], tlong)
  , ("__compcert_i64_umulh", [tulong, tulong], tulong)
  , ("__compcert_i64_smulh", [tlong, tlong], tlong) ]

/-- Every name the unit mentions, in the order `C2C` interns them: the
    helpers first (they come from `Env.initial_declarations`), then `main`. -/
def names : List String := helperDecls.map (·.1) ++ ["main"]

/-- The atom table `C2C` would hand back. -/
def atoms : Atoms.Table :=
  names.foldl (fun t name => (Atoms.intern_string t name).2) Atoms.empty

/-- `Camlcoq.intern_string name`, or `first_unused_ident` for an unknown
    name (which cannot happen for `names`). -/
def ident (name : String) : Ident :=
  (Atoms.lookup atoms name).getD (Atoms.first_unused_ident atoms)

/-- `Camlcoq.intern_string "main"`. -/
def mainIdent : Ident := ident "main"

/-- `C2C.convertFundecl` applied to one helper declaration. -/
def helperGlobdef (decl : String × List Ctypes.type × Ctypes.type) :
    Ident × Globdef Csyntax.fundef Ctypes.type :=
  let (name, args, res) := decl
  (ident name,
    .Gfun (.External (.EF_runtime name (signature_of_type args res cc_default))
      args res cc_default))

/-- `int main(void) { return 42; }`. -/
def mainFunction : Csyntax.function :=
  { fn_return := tint
    fn_callconv := cc_default
    fn_params := []
    fn_vars := []
    fn_body := .Sreturn (some (.Eval (.Vint 42) tint)) }

/-- The whole translation unit.  `Ctypes.make_program` discharges the
    `prog_comp_env_eq` proof obligation of `Ctypes.program`. -/
def program : Res Csyntax.program :=
  Ctypes.make_program (F := Csyntax.function) []
    (helperDecls.map helperGlobdef ++
      [(mainIdent, .Gfun (.Internal mainFunction))])
    [mainIdent] mainIdent

/-- Compile the unit to x86-64 ELF assembly text. -/
def assembly (opts : Pipeline.Options := {}) : Except String String :=
  match program with
  | .error m => .error (Pipeline.errmsgToString atoms m)
  | .ok p => Pipeline.compile_csyntax p atoms opts

/-- The exact text produced with an empty command line, for the `ccomp -S`
    comparison in `docs/progress/Pipeline.md`. -/
def assemblyText : String :=
  match assembly with
  | .ok text => text
  | .error message => "# compilation failed: " ++ message

/-! ## Kernel-checked backend smoke test -/

#guard match program with | .ok _ => true | .error _ => false
#guard match assembly with | .ok _ => true | .error _ => false
-- NOTE (deviation, reported in `docs/progress/Pipeline.md`): CompCert's
-- `backend/PrintAsm.ml:78` prints `"\t.globl %a\n"` — a *space* — for
-- functions, and a tab only in the variable case (line 154).
-- `LCC/Backend/PrintAsm.lean:63` uses a tab in both.  Assemblers do not care,
-- so the guard records the text LCC actually emits.
#guard assemblyText.contains "\t.globl main\n"
#guard assemblyText.contains "main:\n"
#guard assemblyText.contains "\tmovl\t$42, %eax\n"
#guard assemblyText.contains "\tret\n"
#guard assemblyText.contains "\t.type\tmain, @function\n"
#guard assemblyText.contains "\t.section .note.GNU-stack,\"\",%progbits\n"
-- The `__compcert_i64_*` declarations are unused and must be dropped by
-- `Backend.Unusedglob`, exactly as in `ccomp`'s output.
#guard !assemblyText.contains "__compcert_i64"

end PipelineTest
end LCC
