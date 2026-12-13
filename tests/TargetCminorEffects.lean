import LCC.Target.CminorEffects

open LCC LCC.Cminor LCC.Target.Cminor

#print axioms LCC.Target.Cminor.memoryEffects_built
#print axioms LCC.Target.Cminor.advance_sound
#print axioms LCC.Target.Cminor.executeWith_sound
#print axioms LCC.Target.Cminor.executeMemory_sound
#print axioms LCC.Target.Cminor.executeMemory_built

private def pointer : Ident := .xO .xH
private def saved : Ident := .xI .xH
private def ptr : Expr := .Evar pointer

private def sample (body : Stmt) : program :=
  let entry : LCC.Cminor.Function := ⟨signature_main, [], [pointer, saved], 0, body⟩
  ⟨[(.xH, .Gfun (.Internal entry))], [.xH], .xH⟩

private def memoryExample (t : Target) : program :=
  let sz := Expr.Econst (if t.ptr64 then .Olongconst 16 else .Ointconst 16)
  let off := Expr.Econst (if t.ptr64 then .Olongconst 8 else .Ointconst 8)
  let dst := Expr.Ebinop (if t.ptr64 then .Oaddl else .Oadd) ptr off
  sample <| List.foldr Stmt.Sseq (.Sreturn (some (.Evar saved))) [
    .Sbuiltin (some pointer) .EF_malloc [sz],
    .Sstore .Mint32 ptr (.Econst (.Ointconst 73)),
    .Sbuiltin none (.EF_memcpy 4 4) [dst, ptr],
    .Sassign saved (.Eload .Mint32 dst),
    .Sbuiltin none .EF_free [ptr],
    .Sbuiltin none (.EF_debug .xH saved [.Tint]) [.Evar saved]]

private def annot : Handler
  | .EF_annot _ text [], [], m => some ([.Event_annot text []], Vundef, m)
  | _, _, _ => none

private theorem annot_correct [ExternalCalls] (ge : genv) : Handles (effectsBuilt ge) annot := by
  intro ef args m tr v m' h
  unfold annot at h
  split at h
  · cases h
    exact ExtcallAnnotSem.intro [] m [] .evl_match_nil
  · contradiction

#print axioms annot_correct

private def annotationExample := sample <| List.foldr Stmt.Sseq
  (.Sreturn (some (.Econst (.Ointconst 5)))) [
    .Sbuiltin none (.EF_annot .xH "first" []) [],
    .Sbuiltin none (.EF_annot .xH "last" []) []]

private def testEffects (t : Target) : Bool := Id.run do
  let p := memoryExample t
  let some (tr, n, _) := executeMemory t p 32 | return false
  let some (events, r, _) := executeWith t annotationExample annot 10 | return false
  return tr == E0 && n == 73 && (execute t p 32).isNone &&
    (executeMemory t p 8).isNone &&
    (executeMemory t annotationExample 10).isNone &&
    (executeWith t p annot 32).isNone &&
    r == 5 && events == [.Event_annot "first" [], .Event_annot "last" []]

#guard Target.all.all testEffects
