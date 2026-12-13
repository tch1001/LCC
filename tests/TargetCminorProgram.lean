import LCC.Target.CminorProgram

open LCC LCC.Cminor LCC.Target.Cminor

#print axioms LCC.Target.initWrite_zero
#print axioms LCC.Target.initMem_built
#print axioms LCC.Target.storeInit_addr
#print axioms LCC.Target.initMem_genv_next
#print axioms LCC.Target.Cminor.initial_iff
#print axioms LCC.Target.Cminor.semantics_built
#print axioms LCC.Target.Cminor.execute_sound
#print axioms LCC.Target.Cminor.execute_built

private def mainId : Ident := .xH
private def dataId : Ident := .xO .xH
private def ptrId : Ident := .xI .xH

private def sample (t : Target) (targetId : Ident := dataId) (ofs : LCC.Ptrofs := 0) :
    program :=
  let firstByte := Expr.Eload .Mint8unsigned
    (.Eload t.Mptr (.Econst (.Oaddrsymbol ptrId 0)))
  let nextWord := Expr.Eload .Mint32
    (.Econst (.Oaddrsymbol ptrId (BitVec.ofNat 64 t.pointerBytes)))
  let body := Stmt.Sreturn (some (.Ebinop .Oadd firstByte nextWord))
  let entry : LCC.Cminor.Function := ⟨signature_main, [], [], 0, body⟩
  ⟨[(mainId, .Gfun (.Internal entry)),
    (ptrId, .Gvar ⟨(), [.Init_addrof targetId ofs, .Init_int32 7], true, false⟩),
    (dataId, .Gvar ⟨(), [.Init_int32 0x12003456], false, false⟩)], [mainId], mainId⟩

private def initialized (t : Target) : Bool := Id.run do
  let p := sample t
  let some (r, m) := execute t p 2 | return false
  let ge := Genv.globalenv p
  let some dataBlock := Genv.find_symbol ge dataId | return false
  let some ptrBlock := Genv.find_symbol ge ptrId | return false
  let mem : Target.Memory t := ⟨m⟩
  return r == (if t.big_endian then 0x19 else 0x5d) &&
    (execute t p 1).isNone &&
    mem.load t.Mptr ptrBlock 0 == some (.ptr dataBlock 0) &&
    mem.load .Mint32 ptrBlock t.pointerBytes == some (.int 7) &&
    (mem.load .Mint8unsigned ptrBlock (t.pointerBytes + 4)).isNone &&
    (mem.store .Mint32 ptrBlock 0 (.int 0)).isNone &&
    (mem.store .Mint32 dataBlock 0 (.int 0)).isSome &&
    (initial t (sample t (.xO (.xO .xH)))).isNone &&
    (initial t (sample t dataId 0x100000000)).isSome == t.ptr64 &&
    (initial t {p with prog_main := dataId}).isNone

#guard Target.all.all initialized
