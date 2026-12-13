import LCC.Target.Backend

open LCC LCC.Cminor LCC.Target.Cminor

#print axioms LCC.Target.Cminor.replayStep_complete
#print axioms LCC.Target.Cminor.replay_sound
#print axioms LCC.Target.Cminor.replay_complete
#print axioms LCC.Target.Cminor.replayProgram_iff
#print axioms LCC.Target.Cminor.replayProgram_built
#print axioms LCC.Target.Cminor.replayProgram_more
#print axioms LCC.Target.Cminor.closed_result_unique
#print axioms LCC.Target.Cminor.replay_compiled

private def device : Ident := .xO .xH
private def x : Ident := .xI .xH
private def y : Ident := .xO device
private def ptr : Expr := .Econst (.Oaddrsymbol device 0)
private def sample : program :=
  let load := fun id => Stmt.Sbuiltin (some id) (.EF_vload .Mint32) [ptr]
  let diff := Expr.Ebinop .Osub (.Evar y) (.Evar x)
  let body := List.foldr Stmt.Sseq (.Sreturn (some diff))
    [load x, load y, .Sbuiltin none (.EF_annot .xH "delta" [.Tint]) [diff]]
  let main : LCC.Cminor.Function := ⟨signature_main, [], [x, y], 0, body⟩
  ⟨[(.xH, .Gfun (.Internal main)), (device, .Gvar ⟨(), [.Init_int32 0], false, true⟩)],
    [.xH], .xH⟩

private def readEvent (n : LCC.Int32) : Event := .Event_vload .Mint32 device 0 (.EVint n)
private def note (n : LCC.Int32) : Event := .Event_annot "delta" [.EVint n]

private def replayExample (t : Target) : Bool :=
  let run := fun events => (replayProgram t sample events 12).map Prod.fst
  let first := readEvent 3
  let second := readEvent 10
  let full := [first, second, note 7]
  run full == some 7 && run [second, first, note 0xfffffff9] == some 0xfffffff9 &&
    (replayProgram t sample full 2).isNone &&
    (run [first, second]).isNone && (run (full ++ [note 1])).isNone &&
    (run [first, second, note 8]).isNone &&
    (run [.Event_vload .Mint32 .xH 0 (.EVint 3), second, note 7]).isNone &&
    (run [.Event_vload .Mint32 device 4 (.EVint 3), second, note 7]).isNone &&
    (run [.Event_vload .Mint8unsigned device 0 (.EVint 3), second, note 7]).isNone &&
    (run [.Event_vload .Mint32 device 0 (.EVlong 3), second, note 7]).isNone

#guard Target.all.all replayExample
