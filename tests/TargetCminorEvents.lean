import LCC.Target.CminorEvents

open LCC LCC.Cminor LCC.Target.Cminor LCC.Target.EventValues

#print axioms LCC.Target.EventValues.encode_decode
#print axioms LCC.Target.EventValues.represents_built
#print axioms LCC.Target.EventValues.encodeArgs_built
#print axioms LCC.Target.Cminor.vload_built
#print axioms LCC.Target.Cminor.vstore_built
#print axioms LCC.Target.Cminor.eventEffects_built
#print axioms LCC.Target.Cminor.executeEvents_sound
#print axioms LCC.Target.Cminor.executeEvents_built

private def device : Ident := .xO .xH
private def ordinary : Ident := .xI .xH
private def localId : Ident := .xO (.xO .xH)
private def address (id : Ident) : Expr := .Econst (.Oaddrsymbol id 0)

private def programWith (t : Target) (pub : List Ident) : program :=
  let body := List.foldr Stmt.Sseq (.Sreturn (some (.Evar localId))) [
    .Sbuiltin none (.EF_annot .xH "device" [t.Tptr]) [address device],
    .Sbuiltin (some localId) (.EF_vload .Mint8unsigned) [address device],
    .Sbuiltin none (.EF_vstore .Mint8unsigned) [address device, .Econst (.Ointconst 0x141)],
    .Sbuiltin none (.EF_vstore .Mint32) [address ordinary, .Evar localId],
    .Sbuiltin (some localId) (.EF_vload .Mint32) [address ordinary],
    .Sbuiltin (some localId) (.EF_annot_val .xH "value" .Tint) [.Evar localId]]
  let main : LCC.Cminor.Function := ⟨signature_main, [], [localId], 0, body⟩
  ⟨[(.xH, .Gfun (.Internal main)),
    (device, .Gvar ⟨(), [.Init_int32 0], false, true⟩),
    (ordinary, .Gvar ⟨(), [.Init_int32 7], false, false⟩)], pub, .xH⟩

private def input : VolatileInput :=
  fun c id d => if c == .Mint8unsigned && id == device && d == 0 then some (.EVint 0x1234)
    else none

private def expected : Trace :=
  [.Event_annot "device" [.EVptr_global device 0],
   .Event_vload .Mint8unsigned device 0 (.EVint 0x1234),
   .Event_vstore .Mint8unsigned device 0 (.EVint 0x41),
   .Event_annot "value" [.EVint 0x34]]

private def eventTest (t : Target) : Bool := Id.run do
  let p := programWith t [.xH, device]
  let some (tr, result, m) := executeEvents t p input 30 | return false
  let ge := Genv.to_senv (Genv.globalenv p)
  let some dev := ge.find_symbol device | return false
  let some reg := ge.find_symbol ordinary | return false
  let mem : Target.Memory t := ⟨m⟩
  return tr == expected && result == 0x34 &&
    mem.load .Mint32 reg 0 == some (.int 0x34) &&
    (mem.load .Mint8unsigned dev 0).isNone &&
    (executeEvents t p (fun _ _ _ => none) 30).isNone &&
    (executeEvents t p (fun _ _ _ => some (.EVlong 1)) 30).isNone &&
    (executeEvents t (programWith t [.xH]) input 30).isNone &&
    (encode t ge t.Tptr (Vptr reg 0)).isNone &&
    (decode t ge t.Tptr (.EVptr_global ordinary 0)).isNone &&
    (encode t ge t.Tptr (Vptr dev 0x100000000)).isSome == t.ptr64 &&
    (decode t ge t.Tptr (.EVptr_global device 0x100000000)).isSome == t.ptr64 &&
    (encode t ge .Tlong (Vptr dev 0)).isSome == t.ptr64 &&
    (decode t ge .Tint (.EVptr_global device 0)).isSome == !t.ptr64

#guard Target.all.all eventTest
