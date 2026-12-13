import LCC.Target.Cminorgen

open LCC LCC.Cminor LCC.Target.Cminor

#print axioms LCC.Target.efSig_built
#print axioms LCC.Target.malloc_sig
#print axioms LCC.Target.Cminor.lookupCall_target_iff
#print axioms LCC.Target.Cminorgen.sig_preserved
#print axioms LCC.Target.Cminor.standardSemantics_built

private def heap : Ident := .xO .xH
private def mallocId : Ident := .xI .xH

private def sample (t : Target) (arg : Xtype) : program :=
  let size := Expr.Econst (if t.ptr64 then .Olongconst 4 else .Ointconst 4)
  let sig : Signature := ⟨[arg], .Xptr, cc_default⟩
  let body := List.foldr Stmt.Sseq (.Sreturn (some (.Econst (.Ointconst 1)))) [
    .Scall (some heap) sig (.Econst (.Oaddrsymbol mallocId 0)) [size],
    .Sstore .Mint32 (.Evar heap) (.Econst (.Ointconst 0x80000001)),
    .Sbuiltin none .EF_free [.Evar heap]]
  let f : LCC.Cminor.Function := ⟨signature_main, [], [heap], 0, body⟩
  ⟨[(.xH, .Gfun (.Internal f)), (mallocId, .Gfun (.External .EF_malloc))], [.xH], .xH⟩

private def calls (t : Target) : Bool :=
  let run := fun arg => executeStandard t (sample t arg) (fun _ _ _ => none) 18
  (run t.Xsize_t).isSome && (run .Xlong).isSome == t.ptr64 &&
    (run .Xint).isSome == !t.ptr64 && (run .Xptr).isNone

#guard Target.all.all calls
#guard (Target.aarch64 .linux).normalizeResult .Xbool
#guard (Target.aarch64 .linux).normalizeParameter .Xint16unsigned
#guard !(Target.aarch64 .macos).normalizeResult .Xint8signed
#guard !(Target.rv32.normalizeParameter .Xint16signed)
#guard Target.built.normalizeResult .Xint8unsigned
#guard !Target.built.normalizeResult .Xbool
