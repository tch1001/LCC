import LCC.Target.CminorStep

open LCC LCC.Cminor LCC.Target.Cminor

#print axioms LCC.Target.Cminor.readValue_iff
#print axioms LCC.Target.Cminor.acceptArgs_iff
#print axioms LCC.Target.Cminor.evalList_iff
#print axioms LCC.Target.Cminor.prepare_iff
#print axioms LCC.Target.Cminor.runSilent_sound

private def ge : genv := Genv.empty_genv []

private def stack : Expr := .Econst (.Oaddrstack 0)
private def body : Stmt := .Sseq
  (.Sstore .Mint32 stack (.Econst (.Ointconst 42)))
  (.Sreturn (some (.Eload .Mint32 stack)))

private def f (st : Stmt) : LCC.Cminor.Function :=
  ⟨signature_main, [], [], 8, st⟩

private def start (st : Stmt) : State :=
  .Callstate (.Internal (f st)) [] .Kstop Mem.empty

private def ext : ExternalFunction := .EF_external "action" signature_main

private def testStep (t : Target) : Bool := Id.run do
  let some (.external ef [] _ resume) :=
    prepare t ge (.Callstate (.External ext) [] .Kstop Mem.empty) | return false
  let some (.external _ [Vint 7] _ _) :=
    prepare t ge (.State (f body) (.Sbuiltin none ext [.Econst (.Ointconst 7)]) .Kstop
      Vundef (PTree.empty _) Mem.empty) | return false
  return ef == ext &&
    (result (resume (Vint 17) Mem.empty)).map Prod.fst == some 17 &&
    (runSilent t ge 5 (start body)).map Prod.fst == some 42 &&
    (runSilent t ge 4 (start body)).isNone &&
    (runSilent t ge 9 (start (.Sloop .Sskip))).isNone &&
    (runSilent t ge 9 (start (.Sgoto .xH))).isNone &&
    (runSilent t ge 9 (start (.Sseq (.Sgoto .xH) (.Slabel .xH body)))).map Prod.fst == some 42 &&
    (runSilent t ge 9 (.Callstate (.External ext) [] .Kstop Mem.empty)).isNone &&
    acceptArgs t [Vptr .xH 0] [.Xptr] &&
    acceptArgs t [Vptr .xH 0x100000000] [.Xptr] == t.ptr64 &&
    acceptArgs t [Vlong 0] [.Xptr] == t.ptr64 &&
    acceptArgs t [Vint 0] [.Xptr] == !t.ptr64 &&
    !(acceptArgs t [Vint 2] [.Xbool]) &&
    !(acceptArgs t [] [.Xint])

#guard Target.all.all testStep
