import LCC.X86.Binary.Check
import LCC.X86.Binary.Tail
import LCC.X86.Binary.Rip

open LCC LCC.Binary LCC.Binary.Elf

#print axioms signed_imm
#print axioms checkRelocations_sound
#print axioms encode_sound
#print axioms checkBody_sound
#print axioms validate_sound
#print axioms Valid.main
#print axioms validateCompilation
#print axioms Machine.validated_return
#print axioms Machine.image_entry
#print axioms compileConstant_sound
#print axioms Valid.call
#print axioms CallSite.relocated
#print axioms CallSite.step
#print axioms CallSite.roundtrip
#print axioms validated_caller
#print axioms checkSource_sound
#print axioms Valid.jump
#print axioms Valid.tail
#print axioms Valid.rip
#print axioms RipSite.address
#print axioms Initialized.bytes
#print axioms Initial.size
#print axioms Machine.pairImage_entry
#print axioms Machine.eval_condition

private def fail (msg : String) : IO α := throw (IO.userError msg)

private def reject (ok : Bool) (what : String) : IO Unit := do
  if ok then fail s!"accepted {what}"

private def change (b : ByteArray) (i : Nat) := b.set! i (b[i]! + 1)

private def diagnose (u : Input) : IO Unit := do
  for d in u.program.prog_defs do
    let name := u.name d.1
    unless checkDef u d do
      IO.eprintln s!"failed {name}"
      let some ⟨s,_⟩ := locate u d.1 | fail s!"symbol {name}, exported {u.exported d.1}"
      let .Gfun (.Internal fn) := d.2 | fail "non-function"
      let m := propose u.obj (s.obj.off u.obj) 0 fn.fn_code
      let mut pc := 0
      for i in fn.fn_code do
        let some ⟨f,_⟩ := encodeAt u s m pc i | fail s!"unsupported {repr i}"
        let actual := slice u.obj (s.obj.off u.obj + pc) f.obj.length
        if actual != f.obj then fail s!"at {pc}: {repr i}\n{actual} vs {f.obj}"
        pc := pc + f.obj.length
      IO.eprintln s!"size {pc}, object {s.obj.size}, image {s.exe.size}"
      IO.eprintln s!"relocations {repr (rows u.obj s.obj)}"

private def flags (mask : Nat) : Machine.Flags
  | .ZF => mask.testBit 0
  | .CF => mask.testBit 1
  | .PF => mask.testBit 2
  | .OF => mask.testBit 3
  | .SF => mask.testBit 4

private def checkJumps (u : Input) : IO (Nat × List Nat) := do
  let mut nearCount := 0
  let mut tailWidths := ([] : List Nat)
  for (id,d) in u.program.prog_defs do
    let .Gfun (.Internal fn) := d | continue
    let some ⟨s,_⟩ := locate u id | fail "missing symbol"
    let marks := propose u.obj (s.obj.off u.obj) 0 fn.fn_code
    let m := Machine.image u.exe s.exe 0 0x7fffffff0018 0
    let mut pc := 0
    for i in fn.fn_code do
      let some ⟨f,_⟩ := encodeAt u s marks pc i | fail "unexpected encoding"
      if let .Pjmp_s target _ := i then
        let some ⟨t,_⟩ := locate u target | fail "tail target missing"
        let actual := Machine.jumpPC m (s.exe.addr+pc) (flags 0)
        unless actual == some (Int.ofNat t.exe.addr) do fail "bad tail target"
        tailWidths := f.exe.length :: tailWidths
        let last := pc+f.exe.length-1
        reject (validate u.name u.program (change u.obj (s.obj.off u.obj + last))
          (change u.exe (s.exe.off u.exe + last))) "altered tail displacement"
      let label := match i with
        | .Pjcc _ l | .Pjmp_l l => some l
        | _ => none
      if let some l := label then
        let some dest := marks.lookup l | fail "unresolved local label"
        if 2 < f.exe.length then nearCount := nearCount+1
        for k in [0:32] do
          let rs : Asm.regset := fun r => match r with
            | .CR f => .Vint (Machine.flagValue (flags k f))
            | _ => .Vundef
          let some taken := Machine.taken rs i | fail "invalid branch"
          let next := s.exe.addr + (if taken then dest else pc+f.exe.length)
          unless Machine.jumpPC m (s.exe.addr+pc) (flags k) == some (Int.ofNat next) do
            fail s!"incorrect branch destination for {repr i}, flags {k}"
        -- Mutate the displacement identically in both artifacts.
        let last := pc+f.exe.length-1
        reject (validate u.name u.program (change u.obj (s.obj.off u.obj + last))
          (change u.exe (s.exe.off u.exe + last))) "altered branch destination"
      pc := pc + f.exe.length
  return (nearCount,tailWidths)

private def testPair (source preprocessed object image : String) (positive : Bool) : IO Unit := do
  let opts : Pipeline.Options := {}
  let t ← Pipeline.parse_c_file opts source (← IO.FS.readFile preprocessed)
  let atoms := t.c2cState.atoms
  let alloc : IRC.Config := {reserved_registers := t.c2cState.pragmaMetadata.reserved_registers}
  let result := (Pipeline.compile_csyntaxTrace t.csyntax atoms opts t.c2cState.decl_atom alloc).outcome
  let obj ← IO.FS.readBinFile object
  let exe ← IO.FS.readBinFile image
  let .ok p := expanded result atoms opts | fail s!"backend failure {source}"
  let check := validateResult result atoms opts
  if !positive then
    reject (check obj exe) source
    IO.println s!"rejected unsupported {source}"
    return
  unless check obj exe do
    diagnose ⟨names atoms,p,obj,exe⟩
    fail s!"validation failed for {source} {image}"
  let (nears,tails) ← checkJumps ⟨names atoms,p,obj,exe⟩
  if source.contains "tail.c" then
    unless tails.contains 2 && tails.contains 5 do fail "expected both tail jump widths"
  if source.contains "near.c" && nears == 0 then fail "no near branch"
  let some a := lookup obj false true "main" | fail "no object main"
  let some b := lookup exe true true "main" | fail "no linked main"
  for id in variableIds p do
    let some ⟨t,_⟩ := locateData ⟨names atoms,p,obj,exe⟩ id | fail "missing data symbol"
    let x := change obj (t.obj.off obj)
    let y := change exe (t.exe.off exe)
    reject (check x exe) "bad object initializer"
    reject (check obj y) "bad linked initializer"
    reject (check x y) "matching but wrong initializer"
    unless (rows obj a).any (fun r => r.kind == 2 && r.symbol == t.obj.index) do
      fail "expected PC32 reference to initialized data"
  let expected : Option LCC.Int32 :=
    if source.contains "01_return42" then some 42
    else if source.contains "02_arith" then some 30
    else if source.contains "negative" then some (I32.repr (-123456789))
    else none
  let value := compileConstant t.csyntax atoms opts t.c2cState.decl_atom obj exe
  unless value == expected do fail s!"constant gate {source}: {repr value} vs {repr expected}"
  if let some n := value then
    -- The same damaged immediate in both files must not fool the checker.
    reject (check (change obj (a.off obj + 14)) (change exe (b.off exe + 14)))
      "matching but wrong immediate"
    let bias := 0x8000000
    let sp := 0x7fffffff0018
    let ra := 0x102030405060
    let m := Machine.image exe b bias sp ra
    let some final := Machine.run 6 ⟨bias+b.addr,sp,0xdeadbeef,m⟩ | fail "byte fetch"
    unless final.rip == ra && final.rsp == sp+8 && final.rax == n.toNat &&
        Machine.fetch final.mem (sp-8) 8 == digits 8 (sp+8) &&
        Machine.fetch final.mem sp 8 == digits 8 ra do fail "byte-level result or stack"
    IO.println s!"byte execution returned {n.toNat}"
  if source.contains "caller.c" then
    let some t := lookup exe true true "forty_two" | fail "missing leaf"
    let some (.Gfun (.Internal f)) := PTree.get p.prog_main (prog_defmap p) | fail "no main"
    let some (.Pcall_s id sg) := (f.fn_code[(4 : Nat)]? : Option Asm.Instruction) | fail "no call"
    let some (.Gfun (.Internal g)) := PTree.get id (prog_defmap p) | fail "no target"
    unless decide (f.fn_code = callerCode id sg ∧ g.fn_code = constantMain 42) do
      fail s!"unexpected caller program {repr f.fn_code}"
    let bias := 0x8000000
    let sp := 0x7fffffff0018
    let ra := 0x102030405060
    let m := Machine.pairImage exe b t bias sp ra
    let some final := Machine.run 13 ⟨bias+b.addr,sp,0xdeadbeef,m⟩ | fail "caller byte fetch"
    unless final.rip == ra && final.rsp == sp+8 && final.rax == 43 &&
        Machine.fetch final.mem (sp-16) 8 == digits 8 (bias+b.addr+18) &&
        Machine.fetch final.mem (sp-24) 8 == digits 8 (sp-8) do fail "bad call or stack"
    IO.println s!"relocated CALL and two returns yielded {final.rax}"
  reject (check (change obj (a.off obj)) exe) "bad object opcode"
  reject (check obj (change exe (b.off exe + b.size-1))) "bad linked return"
  reject (check (change obj ((sh obj a.table).off + 24*a.index + 16)) exe) "wrong symbol size"
  for idx in tables obj a do
    let pos := (sh obj idx).off
    reject (check (change obj (pos+12)) exe) "wrong relocation symbol"
    reject (check (change obj (pos+16)) exe) "wrong relocation addend"
    reject (check (change obj pos) exe) "wrong relocation place"
    reject (check (change obj (pos+8)) exe) "wrong relocation type"
    for r in rows obj a do
      if decide (Overlaps a r) then
        reject (check obj (change exe (b.off exe + (r.place-a.addr)))) "wrong target"
  IO.println s!"validated {source} {(definedIds p).length} functions, {(rows obj a).length} text relocations"

def main (args : List String) : IO Unit := do
  let dir :: sources := args | fail "need directory and sources"
  for source in sources do
    let path := dir ++ "/" ++ ((System.FilePath.mk source).fileName.getD "unit")
    for model in ["-pie", "-no-pie"] do
      testPair source (path ++ ".i") (path ++ ".o") (path ++ model) (!source.contains "13_globals_init")
