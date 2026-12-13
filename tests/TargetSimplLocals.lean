import LCC.Target.SimplLocalsBackend
import LCC.Driver.Clflags

open LCC LCC.Ctypes LCC.Target.SimplLocals

#print axioms environment_eq
#print axioms simplStmt_built
#print axioms storeParams_built
#print axioms transfProgram_built
#print axioms signature_preserved
#print axioms function_layout
#print axioms symbols_preserved
#print axioms transfProgram_correct
#print axioms execute_sound
#print axioms compileFor_iff
#print axioms compileFor_simulation
#print axioms execute_compiled

private def callee : Ident := .xO .xH
private def parameter : Ident := .xI .xH
private def small := type.Tint .I8 .Unsigned noattr
private def ptr := type.Tpointer small noattr

private def narrow : Clight.function :=
  ⟨type_int32s, cc_default, [(parameter, small)], [], [],
    .Sreturn (some (.Evar parameter small))⟩

private def sample : Res Clight.program :=
  let code := Clight.statement.Ssequence
    (.Scall (some parameter) (.Evar callee (Clight.type_of_function narrow))
      [.Econst_int 511 type_int32s])
    (.Sreturn (some (.Etempvar parameter type_int32s)))
  let entry : Clight.function := ⟨type_int32s, cc_default, [], [],
    [(parameter, type_int32s)], code⟩
  make_program [] [(.xH, .Gfun (.Internal entry)), (callee, .Gfun (.Internal narrow))] [.xH] .xH

private def run (t : Target) (dbg : Bool) : Bool :=
  letI : CompilerOptions := { (inferInstance : CompilerOptions) with debug := dbg }
  Id.run do
    let .ok p := sample | return false
    let .ok (some (tr, n, _)) := execute t p (fun _ _ _ => none) 50 | return false
    let .ok f := transfFunction t narrow | return false
    let .error _ := transfFunction t { narrow with fn_temps := narrow.fn_params } | return false
    let .Sbuiltin _ (.EF_debug _ _ [k]) _ _ := debugTemp t parameter ptr | return false
    let .Sbuiltin _ (.EF_debug _ _ [k']) _ _ := debugVar t parameter small | return false
    if !f.fn_vars.isEmpty || k != t.Tptr || k' != t.Tptr || n != 255 || tr != E0 then
      return false
    let norm := t == .aarch64 .linux
    return match f.fn_body with
      | .Ssequence (.Sbuiltin ..) (.Ssequence (.Sset _ (.Ecast ..)) (.Sreturn _)) => dbg && norm
      | .Ssequence (.Sbuiltin ..) (.Sreturn _) => dbg && !norm
      | .Ssequence (.Sset _ (.Ecast ..)) (.Sreturn _) => !dbg && norm
      | .Sreturn _ => !dbg && !norm
      | _ => false

#guard Target.all.all fun t => run t false && run t true
