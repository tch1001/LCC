import LCC.Target.CminorBuiltins

open LCC LCC.Cminor LCC.Target.Cminor

#print axioms LCC.Target.Cminor.knownEffects_built
#print axioms LCC.Target.Cminor.standardEffects_built
#print axioms LCC.Target.Cminor.standardSemantics_built
#print axioms LCC.Target.Cminor.executeStandard_sound
#print axioms LCC.Target.Cminor.executeStandard_built

private def idDiv : Ident := .xO .xH
private def tmp : Ident := .xI .xH
private def sigDiv := standard_builtin_sig .BI_i64_udiv
private def sigSwap := standard_builtin_sig .BI_i32_bswap
private def noInput : VolatileInput := fun _ _ _ => none

private def sample (name : String) (divisor : LCC.Int64) (sg : Signature := sigSwap) : program :=
  let body := List.foldr Stmt.Sseq (.Sreturn (some (.Evar tmp))) [
    .Scall (some tmp) sigDiv (.Econst (.Oaddrsymbol idDiv 0))
      [.Econst (.Olongconst 100), .Econst (.Olongconst divisor)],
    .Sbuiltin (some tmp) (.EF_builtin "__builtin_bswap32" sg) [.Eunop .Ointoflong (.Evar tmp)],
    .Sbuiltin none (.EF_annot .xH "answer" [.Tint]) [.Evar tmp]]
  let main : LCC.Cminor.Function := ⟨signature_main, [], [tmp], 0, body⟩
  ⟨[(.xH, .Gfun (.Internal main)), (idDiv, .Gfun (.External (.EF_runtime name sigDiv)))],
    [.xH], .xH⟩

private def builtinTest (t : Target) : Bool := Id.run do
  let correct := "__compcert_i64_udiv"
  let p := sample correct 4
  let some (tr,n,_) := executeStandard t p noInput 20 | return false
  let handler := standardHandler t (Genv.to_senv (Genv.globalenv p)) noInput
  let ppc := match t with | .powerpc .. => true | _ => false
  return tr == [.Event_annot "answer" [.EVint 0x19000000]] && n == 0x19000000 &&
    (executeStandard t (sample correct 0) noInput 20).isNone &&
    (executeStandard t (sample correct 4 sigDiv) noInput 20).isNone &&
    (executeStandard t (sample "__unknown" 4) noInput 20).isNone &&
    (executeEvents t p noInput 20).isNone &&
    (handler (.EF_external correct sigDiv) [Vlong 100, Vlong 4] Mem.empty).isNone &&
    (handler (.EF_builtin "__builtin_isel" Target.Builtins.PowerBuiltin.isel.sig)
      [Vint 0, Vint 6, Vint 7] Mem.empty).isSome == ppc

#guard Target.all.all builtinTest
