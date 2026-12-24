/- Differential check of linked programs with calls. Native exit status is
   read after the machine run and never used as an input to it. A program
   is checked as a pair of object and image, and again as an image alone.
   Local or zero-initialized variables are supported by the latter only.
   Programs which store through pointers to local variables are accepted
   with their run, and the static check has to refuse them. Calls to `write`,
   `strlen`, `printf` and other functions are answered by a console which
   reads the registers and the memory of the machine, those to `malloc` and
   `free` by regions which are used again. The text has to be that
   of the native run. Programs with long runs are not run, only their
   certificates are checked. Images which do not behave as their source have
   to be refused. The Asm is that of the program with an import for each
   kind of call with extra arguments. Programs which copy small structures
   through a register run by `Raw.semantics`, with the marks of the compiler.
   Programs which call `memcpy`, `strcpy` and others that write memory run by
   `Strict.semantics`, and on the machine their pieces are written from the
   words of the arguments. -/
import LCC.X86.Binary.Check
import LCC.X86.Binary.Calls.Visit
import LCC.X86.Binary.Calls.ImageExternal
import LCC.X86.Binary.Calls.Functions
import LCC.X86.Binary.Calls.Allocator
import LCC.X86.Binary.Calls.Strings
import LCC.X86.AsmexpandProof.Library
import LCC.Cparser.ObjectConsole
import LCC.Cparser.ObjectString
import LCC.Driver.Integration.ObjectWide
import LCC.Driver.Integration.ObjectStatic

open LCC LCC.Binary LCC.Binary.Calls LCC.Integration

private def fail (msg : String) : IO α := throw (IO.userError msg)

private def say (msg : String) : IO Unit := do (← IO.getStdout).putStr (msg ++ "\n")

private def flagPattern (mask : Nat) : Calls.Flags
  | .CF => mask.testBit 0
  | .ZF => mask.testBit 1
  | .OF => mask.testBit 2
  | .SF => mask.testBit 3
  | .PF => mask.testBit 4

open LCC.Cparser.CSemantics.Objects (Arg Reader Writer)
open LCC.Cparser.CSemantics.Objects.Console (library printed)

private def console : AsmexpandProof.Open.Meaning := AsmexpandProof.Open.meaning library

private def written : Writer := LCC.Cparser.CSemantics.Objects.Strings.console

/-- The functions as effects on places by argument and offset. -/
private def _root_.LCC.Binary.Calls.Service.effects : Service → Writer
  | .reads _ => library.writer
  | .writes W => W

/-- All states of the expanded execution, the final one last, and the events. -/
private partial def follow (F : Service) (H : AsmexpandProof.Raw.Marks) (ge : Asm.genv) (st : Asm.State) (seen : Array Asm.State) (tr : Array Event) :
    Array Asm.State × Asm.State × Array Event :=
  match F.tick H ge st with
  | some (st',t) => follow F H ge (tidy st') (seen.push st) (tr ++ t)
  | none => (seen,st,tr)

/-- A console function on the words and bytes of the machine. -/
private def answer (g : Nat → Int → LCC.Byte) {α : Type} : Reader α → Option α
  | .done a => some a
  | .fail => none
  | .read i o k => answer g (k (g i o))

/-- A long argument may be a number or a pointer. -/
private def readings : List Typ → List LCC.Int64 → List (List Arg)
  | .Tint :: ts, w :: ws => (readings ts ws).map (.int (low w) :: ·)
  | .Tlong :: ts, w :: ws => (readings ts ws).flatMap fun as => [.pointer :: as,.long w :: as]
  | .Tfloat :: ts, w :: ws => (readings ts ws).map (.float (Float.of_bits w) :: ·)
  | .Tsingle :: ts, w :: ws => (readings ts ws).map (.single (Float32'.of_bits (low w)) :: ·)
  | [], [] => [[]]
  | _, _ => []

/-- The return of an external function on the machine, with a word in RAX or
    XMM0. It leaves other contents in the free stack and in all registers of
    the caller. -/
private def back (seed lo : Nat) (vector : Bool) (v : LCC.Int64) (s : State) : State :=
  let sp := (s.regs rsp).toNat
  let free := (Array.range (sp-lo)).map fun i => (i*41 + seed) % 256
  let junk (i : Nat) : LCC.Int64 := BitVec.ofNat 64 ((seed+i) * 0x9e3779b97f4a7c15)
  let mem := s.mem
  ⟨BitVec.ofNat 64 (LCC.Binary.Calls.read mem sp 8),
    fun r => if r = rsp then BitVec.ofNat 64 (sp+8) else if r = 0 && !vector then v else if r ∈ callee then s.regs r else junk r.val,
    flagPattern (seed*5+3),fun b => if lo ≤ b ∧ b < sp then free.getD (b-lo) 0 else mem b,
    fun r => if r = 0 && vector then v else junk (r.val + 100)⟩

/-- An external function on the machine, by its effect. The upper halves of
    small results are arbitrary. -/
private def invoke (W : Writer) (x : Import) (seed lo : Nat) (s : State) : Option (State × Trace) := do
  let ws := (← AsmexpandProof.Open.places x.sig).map (·.word s)
  let g (i : Nat) (o : Int) : LCC.Byte := BitVec.ofNat 8 (s.mem (reach ws i o).toNat)
  let e ← (readings (LCC.proj_sig_args x.sig) ws).findSome? fun as => answer g (W x.name x.sig as)
  let sp := (s.regs rsp).toNat
  guard (sp % 16 = 8 ∧ lo ≤ sp ∧ (x.sig.sig_cc.cc_vararg.isSome → (low (s.regs 0)).toNat ≤ 8))
  let v ← match e.value with
    | .number (.Vint n) => some (BitVec.ofNat 64 (n.toNat + (seed % 7) * 2^32))
    | .number (.Vlong n) => some n
    | .number (.Vfloat f) => some (Float.to_bits f)
    | .number (.Vsingle f) => some (BitVec.ofNat 64 ((Float32'.to_bits f).toNat + (seed % 5) * 2^32))
    | .number _ => none
    | .pointer i o => some (reach ws i o)
  let mem := (e.writes.foldl (fun mm w =>
    let bytes := (poured ws mm w.2.2).toArray
    let a := (reach ws w.1 w.2.1).toNat
    fun b => if a ≤ b ∧ b < a + bytes.size then bytes.getD (b-a) 0 else mm b) s.mem)
  return (back seed lo (decide (AsmexpandProof.Open.outcome x.sig = .FR .XMM0)) v { s with mem },
    Cparser.CSemantics.Objects.events e.log)

/-- One address on the way of the program. -/
private structure Stop where
  pc : Nat
  gate : Option Import := none
  /-- The block of the Asm made by a call of `malloc`. -/
  made : Option LCC.Block := none

/-- Memory for `malloc` on the machine, with all regions so far and those
    which are free again. -/
private structure Heap where
  base : Nat
  next : Nat
  blocks : List (LCC.Block × Nat × Nat) := []
  spare : List (Nat × Nat) := []

/-- The bytes for a block, where every one has its own. -/
private def rounded (n : Nat) : Nat := (n + 32) / 16 * 16

/-- Calls of `malloc` and `free` on the machine. The last free region which is
    large enough is used again. The contents of new and of free regions, and
    the bytes after a region, change. -/
private def Heap.call (h : Heap) (b : Option LCC.Block) (seed lo : Nat) (s : State) : Option (Heap × State) := do
  let sp := (s.regs rsp).toNat
  guard (sp % 16 = 8 ∧ lo ≤ sp)
  let a := (s.regs 7).toNat
  let fill (a n : Nat) (s : State) : State := let mem := s.mem
    { s with mem := fun c => if a ≤ c ∧ c < a + n then (c*59 + seed) % 256 else mem c }
  match b with
  | some b =>
    let (at',h) := match h.spare.find? fun x => decide (rounded a ≤ x.2) with
      | some x => (x,{ h with spare := h.spare.erase x })
      | none => ((h.next,rounded a),{ h with next := h.next + rounded a })
    return ({ h with blocks := (b,at'.1,a) :: h.blocks },fill at'.1 at'.2 (back seed lo false (BitVec.ofNat 64 at'.1) s))
  | none =>
    if a = 0 then return (h,back seed lo false 0 s)
    let x ← h.blocks.find? fun x => decide (x.2.1 = a)
    guard !(h.spare.any fun y => decide (y.1 = a))
    return ({ h with spare := (a,rounded x.2.2) :: h.spare },fill a (rounded x.2.2) (back seed lo false 5 s))

/-- Memory outside the given regions of `old`, inside them from arrays. -/
@[noinline] private def region (old : Machine.Mem) (parts : List (Nat × Array Nat)) (a : Nat) : Nat :=
  match parts.find? fun x => decide (x.1 ≤ a ∧ a - x.1 < x.2.size) with
  | some x => x.2.getD (a - x.1) 0
  | none => old a

private def cells (m : Machine.Mem) (lo n : Nat) : Array Nat := (Array.range n).map fun i => m (lo+i)

private def tabulateMem (m : Machine.Mem) (ranges : List (Nat × Nat)) : List (Nat × Array Nat) :=
  ranges.map fun x => (x.1,cells m x.1 x.2)

/-- Tabulate registers and flags, which are functions as well. -/
private def tabulated (s : Calls.State) : Calls.State :=
  let regs := (Array.range 16).map fun i => s.regs (Fin.ofNat 16 i)
  let xmm := (Array.range 16).map fun i => s.xmm (Fin.ofNat 16 i)
  let flags := #[s.flags .ZF,s.flags .CF,s.flags .PF,s.flags .SF,s.flags .OF]
  { s with
    regs := fun r => regs.getD r.val 0
    xmm := fun r => xmm.getD r.val 0
    flags := fun | .ZF => flags.getD 0 false | .CF => flags.getD 1 false | .PF => flags.getD 2 false
                 | .SF => flags.getD 3 false | .OF => flags.getD 4 false }

/-- Replay from the caller used in the proof of inhabitation, with other
    registers, flags, stack contents, addresses and undefined flags. The
    result is the printed text. -/
private def replay (W : Writer) (T : List Fn) (V : List Var) (main : Fn) (last : LCC.Mem) (pcs : Array Stop) (depth : Nat)
    (n : LCC.Int32) (tr : Trace) (seed : Nat) : IO Unit := do
  -- Absolute addresses in the image are right at one place only.
  let bias := if T.any Fn.fixed then 0 else seed * 0x10000000
  -- Programs without external functions make no use of an aligned stack.
  let sp := 0x7fffffffe008 - seed*(if main.imports.isEmpty then 24 else 48)
  let ra := 0x7fff00001234 + seed
  let junk (i : Nat) : LCC.Int64 := BitVec.ofNat 64 ((seed+i) * 0x9e3779b97f4a7c15)
  let before : State := ⟨0,fun r => junk r.val,flagPattern (seed*7),fun a => (a*37 + seed) % 256,
    fun r => junk (r.val + 50)⟩
  let entry := callerState (pieces T V bias) main.addr bias sp ra before
  let lo := sp - depth
  let data := V.map fun v => (bias + v.addr,v.size)
  let mut heap : Heap := ⟨0x100000000000 + seed*0x5550,0x100000000000 + seed*0x5550,[],[]⟩
  let old := region entry.mem (tabulateMem entry.mem ((lo,sp + 64 - lo) :: data))
  let mut s := entry
  let mut count := 0
  let mut out : Array Event := #[]
  for ⟨pc,gate,made⟩ in pcs do
    if s.regs rsp == entry.regs rsp + 8 then fail "returned too early"
    unless s.rip == BitVec.ofNat 64 (bias+pc) do fail s!"machine at {s.rip}, expected {bias+pc}"
    let next : Option (Heap × State × Trace) := match gate with
      | some x =>
        if managing x.name then (heap.call made (seed*23+count) lo s).map fun (h,t) => (h,t,[])
        else (invoke W x (seed*23+count) lo s).map (heap,·)
      | none => (Calls.step (flagPattern (seed*19+count*13)) s).map fun t => (heap,t,[])
    let some (h,t,e) := next | fail s!"step failed at {pc}"
    heap := h
    let t := tabulated t
    out := out ++ e
    count := count+1
    -- Writes outside this region are found by the check of the last state,
    -- which only then drops the chain of single writes.
    if count % 64 == 0 then
      for a in [lo-16:lo] do unless t.mem a == old a do fail "write below the measured depth"
      for a in [sp:sp+16] do unless t.mem a == old a do fail "write above the return slot"
      s := { t with mem := region old (tabulateMem t.mem ((lo,depth) :: (heap.base,heap.next - heap.base) :: data)) }
    else s := t
  unless s.regs rsp == entry.regs rsp + 8 && s.rip == BitVec.ofNat 64 ra && low (s.regs 0) == n do
    fail "concrete return value, address or stack pointer disagrees"
  unless out.toList == tr do fail "other events on the machine"
  for r in callee do
    unless s.regs r == entry.regs r do fail s!"register {r.val} was not restored"
  for a in [lo-64:lo] do unless s.mem a == old a do fail "write below the measured depth"
  for a in [sp:sp+64] do unless s.mem a == old a do fail "write above the return slot"
  -- The variables and the blocks in use end with the contents of the Asm memory.
  -- A region used again belongs to the last block which got it.
  let used := heap.blocks.filter fun x => !(heap.spare.any fun y => decide (y.1 = x.2.1)) &&
    (heap.blocks.find? fun y => decide (y.2.1 = x.2.1)).any fun y => decide (y.1 = x.1)
  for (b,a,n) in V.map (fun v => (v.block,bias + v.addr,v.size)) ++ used do
    for i in [0:n] do
      match cell last b i with
      | .Byte b => unless s.mem (a + i) == b.toNat do fail "variable differs from Asm"
      | .Fragment (.Vptr b o) _ k =>
        let some x := (V.find? fun v => decide (v.block = b)).map (bias + ·.addr) <|>
          (T.find? fun f => decide (f.block = b)).map (bias + ·.addr) <|>
          (heap.blocks.find? fun x => decide (x.1 = b)).map (·.2.1) | fail "variable holds another address"
        unless s.mem (a + i) == byteOf (BitVec.ofNat 64 x + o).toNat (7-k) do
          fail "address in a variable differs from Asm"
      | _ => pure ()

private def changed (b : ByteArray) (i : Nat) (bit : UInt8) : ByteArray := b.set! i (b[i]! ^^^ bit)

private def damaged (T : List Fn) (id : Ident) (i : Nat) (bit : Nat) : List Fn :=
  T.map fun f => if f.id = id then { f with body := f.body.set i (f.body[i]! ^^^ bit) } else f

/-- The execution of the expanded Asm, for comparison. -/
private structure Expected where
  p : Asm.program
  last : LCC.Mem
  states : Array Asm.State
  result : LCC.Int32
  events : Trace
  depth : Nat
  /-- Whether conditions on the run are needed. -/
  guarded : Bool
  /-- Whether external functions are called. -/
  «open» : Bool
  /-- Where copies of bytes start, if there are any. -/
  marks : Option AsmexpandProof.Raw.Marks
  /-- What the external functions do. -/
  service : Service

private def Expected.at (x : Expected) : AsmexpandProof.Raw.Marks := x.marks.getD AsmexpandProof.Raw.nowhere

/-- Addresses of the instructions, and the external functions entered there.
    Several of them may have one address: `printf` has one import for each
    kind of its extra arguments. Functions with code in the image are run. -/
private def Expected.pcs (x : Expected) (T : List Fn) : Array Stop :=
  (Array.range x.states.size).flatMap fun i => match x.states[i]? with
    | none => #[]
    | some st => (External.visited T st).toArray.map fun a =>
      let gate := match st with
        | .State rs _ => match rs .PC with
          | .Vptr b _ => T.head?.bind fun f => f.imports.find? fun y => decide (y.block = b) && y.helper.isNone
          | _ => none
      let made := match gate, x.states[i+1]? with
        | some y, some (Asm.State.State rs _) => if y.name = "malloc" then match rs (.IR .RAX) with
          | .Vptr b _ => some b
          | _ => none else none
        | _, _ => none
      ⟨a,gate,made⟩

private def Expected.long (x : Expected) : Bool := 20000 < x.states.size

private def Expected.run (x : Expected) (T : List Fn) (V : List Var) (seeds : List Nat) : IO Unit := do
  let some main := T.find? fun f => f.id = x.p.prog_main | fail "no main"
  let pcs := x.pcs T
  for seed in seeds do replay x.service.effects T V main x.last pcs x.depth x.result x.events seed

private def Expected.measured (x : Expected) : Option Nat → Bool
  | some d => d = x.depth
  | none => false

private def Expected.pair (x : Expected) (nm : Ident → String) (obj exe : ByteArray) : Bool :=
  if x.guarded then x.measured (checkRun nm x.p obj exe (x.states.size+1)) else Calls.check nm x.p obj exe

private def Expected.within (x : Expected) (nm : Ident → String) (exe : ByteArray) (steps : Nat) : Option Nat :=
  match x.service, x.marks with
  | .writes W, _ => checkImageWrites W x.at nm x.p exe steps
  | .reads _, some H => checkImageRawWith console H nm x.p exe steps
  | .reads _, none => if x.open then checkImageWith console nm x.p exe steps else checkImageRun nm x.p exe steps

private def Expected.static (x : Expected) (nm : Ident → String) (exe : ByteArray) : Bool :=
  match x.marks with
  | some H => checkImageRaw H nm x.p exe
  | none => checkImage nm x.p exe

private def Expected.image (x : Expected) (nm : Ident → String) (exe : ByteArray) : Bool :=
  if x.guarded then x.measured (x.within nm exe (x.states.size+1)) else x.static nm exe

private def expect (source : String) (p : Asm.program) (marks : Option AsmexpandProof.Raw.Marks) (guarded «open» : Bool)
    (service : Service := .reads console) : IO Expected := do
  let H := marks.getD AsmexpandProof.Raw.nowhere
  let some st := AsmexpandProof.start p | fail "no startup state"
  let (sts,last,tr) := follow service H (Genv.globalenv p) st #[] #[]
  let some n := AsmexpandProof.exitAt (Genv.globalenv p).genv_next last | fail s!"expanded Asm did not return for {source}"
  let measured fuel := if «open» || marks.isSome then External.survey (fun _ => true) service p fuel H else depthOf p fuel
  let some depth := measured (sts.size+1) | fail "no depth"
  let .State _ memory := last
  let x : Expected := ⟨p,memory,sts,n,tr.toList,depth,guarded,«open»,marks,service⟩
  unless x.long || (measured sts.size).isNone do fail "depth accepted on exhaustion"
  return x

private def bit (i : Nat) : UInt8 := 1 <<< (UInt8.ofNat (i % 8))

private def constants (T : List Fn) : List (Nat × Bytes) :=
  (T.flatMap Fn.pool).foldl (fun l x => if l.any fun y => decide (y = x) then l else l ++ [x]) []

/-- One changed bit at every byte of code and data, in the object, the
    image or both. Changes of the image are also given to the certificates
    alone, which only decode its bytes. They accept redundant encodings, such
    as a scale without an index. -/
private def checkPair (nm : Ident → String) (x : Expected) (obj exe : ByteArray) : IO (Nat × Nat) := do
  let p := x.p
  let u : Input := ⟨nm,p,obj,exe⟩
  unless x.pair nm obj exe do fail "rejected pair"
  if x.guarded then
    if Calls.check nm p obj exe then fail "conditions are not needed"
    if (checkRun nm p obj exe x.states.size).isSome then fail "accepted on exhaustion"
  let some (T,V) := Calls.table u | fail "no table"
  x.run T V (if x.long then [0] else [0,1,2])
  let mut mutations := 0
  let mut equivalent := 0
  let mut regions := []
  for f in T do
    let some ⟨s,_⟩ := locate u f.id | fail "unlocated"
    regions := (f.id,s,f.body.length) :: regions
    for i in [0:f.body.length] do
      let T' := damaged T f.id i (bit i).toNat
      if certified p T' V then
        unless x.long do x.run T' V [5]
        equivalent := equivalent+1
      else mutations := mutations+1
  for v in V do
    let some ⟨s,_⟩ := locateData u v.id | fail "unlocated"
    regions := (v.id,s,v.size) :: regions
  for (id,s,n) in regions do
    for i in [0:n] do
      let o := if i % 3 = 1 then obj else changed obj (s.obj.off obj + i) (bit i)
      let e := if i % 3 = 0 then exe else changed exe (s.exe.off exe + i) (bit i)
      if x.pair nm o e then fail s!"accepted modified {nm id}+{i}"
      mutations := mutations+1
  return (mutations,equivalent)

private def checkAlone (nm : Ident → String) (x : Expected) (exe : ByteArray) : IO String := do
  let p := x.p
  let u : Calls.Image := ⟨nm,p,exe⟩
  unless x.image nm exe do fail "rejected image"
  if x.guarded then
    if x.service matches .reads _ then if x.static nm exe then fail "conditions are not needed"
    if (x.within nm exe x.states.size).isSome then fail "accepted on exhaustion"
  let some (T,V) := u.table x.at | fail "no table"
  let report := s!"{(x.pcs T).size} instructions of {T.length} functions, {V.length} variables, depth {x.depth}"
  if x.long then return report
  x.run T V [0,1,2]
  let mut mutations := 0
  let mut equivalent := 0
  for (id,n,type) in T.map (fun f => (f.id,f.body.length,2)) ++ V.map fun v => (v.id,v.size,1) do
    let some ⟨(s,g),_⟩ := u.at type id | fail "unlocated"
    for i in [0:n] do
      let e := changed exe (g.off + (s.addr - g.addr) + i) (bit i)
      let written := (relocations exe).any (Relocation.covers (s.addr + i))
      if g.addr + g.filed ≤ s.addr + i then pure ()
      else if type = 1 && !written then
        if x.image nm e then fail s!"accepted modified variable {nm id}+{i}"
        mutations := mutations+1
      -- Every accepted image has to behave as the original.
      else if x.image nm e then
        let some (T',V') := Image.table ⟨nm,p,e⟩ x.at | fail "no table"
        x.run T' V' [5]
        equivalent := equivalent+1
      else mutations := mutations+1
  -- Constants outside of the variables, as of floating point.
  let pool := constants T
  for (a,b) in pool do
    let some g := (segments exe).find? fun g => decide (g.Contains a b.length) | fail "constant is not loaded"
    let code := u.imports.any fun y => y.helper.isSome && y.addr = a
    for i in [0:b.length] do
      let e := changed exe (g.off + (a - g.addr) + i) (bit i)
      if x.image nm e then
        unless code do fail s!"accepted modified constant {a}+{i}"
        let some (T',V') := Image.table ⟨nm,p,e⟩ x.at | fail "no table"
        x.run T' V' [5]
        equivalent := equivalent+1
      else mutations := mutations+1
  -- Every bit of the relocation table which gives an address to a variable.
  if let (some a,some n) := (tag exe 7,tag exe 8) then
    if let some g := (segments exe).find? fun g => decide (g.Contains a n) then
      for k in [0:n/24] do
        let r := loadedWord exe (a + 24*k)
        if V.any fun v => decide (v.addr ≤ r ∧ r < v.addr + v.size) then
          for i in [0:192] do
            if x.image nm (changed exe (g.off + (a - g.addr) + 24*k + i/8) (bit i)) then
              fail s!"accepted modified relocation {k}+{i}"
            mutations := mutations+1
  -- Every bit by which an external function is found: the jump of its entry,
  -- the relocation of the slot, the symbol and its name, and for slots which
  -- the first call fills the way to the resolver. Functions may be weak.
  for y in u.imports do if y.helper.isNone then
    let some slot := slotOf exe y.addr | fail "no slot"
    let first := tag exe 23 |>.getD 0
    let some k := (List.range ((tag exe 2).getD 0 / 24)).find? fun k => decide (loadedWord exe (first + 24*k) = slot)
      | fail "no relocation"
    let r := first + 24*k
    let some symbols := tag exe 6 | fail "no symbols"
    let some strings := tag exe 5 | fail "no strings"
    let symbol := symbols + 24*(loadedWord exe (r + 8) / 2^32)
    let entry := landed exe y.addr + 6 - y.addr
    let mut places := [(y.addr,entry),(r,24),(symbol,5),(symbol + 6,2),
      (strings + loadedWord exe symbol % 2^32,y.name.utf8ByteSize + 1)]
    unless eager exe do
      let a := landed exe (loadedWord exe slot)
      let some x := loadedBytes exe a 10 | fail "no way to the resolver"
      places := (slot,8) :: (a,10) :: ((((a + 10 : Nat) : Int) + signed (x.drop 6)).toNat,12) :: places
    for (a,n) in places do
      let some g := (segments exe).find? fun g => decide (g.Contains a n) | fail "outside of all segments"
      for i in [0:n] do for j in [0:8] do
        unless (a+i,j) == (symbol + 4,1) do
          -- The calls go to the same address as before, so it has to be known.
          let e := changed exe (g.off + (a - g.addr) + i) (bit j)
          if door e y.name = some y.addr || i % 8 = j && x.image nm e then
            fail s!"accepted modified import {y.name} at {a}+{i}, bit {j}"
          mutations := mutations+1
  let helpers := u.imports.filterMap fun y => y.helper.map fun _ => y.name
  let report := if helpers.isEmpty then report else s!"{report}, runs {", ".intercalate helpers}"
  return s!"{report}, {pool.length} constants, image: {mutations} mutations rejected, {equivalent} redundant encodings"

/-- The certificates alone, for programs with long runs: this theorem holds
    for the depth of the whole stack. A sample of changed bits is refused. -/
private def checkStatic (nm : Ident → String) (p : Asm.program) (marks : Option AsmexpandProof.Raw.Marks)
    (exe : ByteArray) : IO String := do
  let u : Calls.Image := ⟨nm,p,exe⟩
  let H := marks.getD AsmexpandProof.Raw.nowhere
  let accepted e := match marks with | some H => checkImageRaw H nm p e | none => checkImage nm p e
  unless accepted exe do fail "rejected image"
  let some (T,V) := u.table H | fail "no table"
  let mut mutations := 0
  for f in T do
    let some ⟨(s,g),_⟩ := u.at 2 f.id | fail "unlocated"
    for k in [0:4] do
      let i := (k*(f.body.length/4) + k) % f.body.length
      let T' := damaged T f.id i (bit i).toNat
      unless certified p T' V do
        if accepted (changed exe (g.off + (s.addr - g.addr) + i) (bit i)) then
          fail s!"accepted modified {nm f.id}+{i}"
        mutations := mutations+1
  return s!"{T.length} functions, {V.length} variables, {(constants T).length} constants, image: {mutations} mutations rejected"

/-- The options in the source, as for the driver in the script. -/
private def options (text : String) : Pipeline.Options :=
  let line := ((text.splitOn "\n").find? fun l => (l.splitOn "// FLAGS:").length > 1).getD ""
  let has (o : String) : Bool := (line.splitOn o).length > 1
  { flags := { Clflags.defaultFlags with
      option_fstruct_passing := has "-fstruct-passing"
      option_fpacked_structs := has "-fpacked-structs"
      option_funstructured_switch := has "-funstructured-switch" } }

private def checkFiles (mode source preprocessed object image status output : String) : IO Unit := do
  let options := options (← IO.FS.readFile source)
  let some c := capture options source (← IO.FS.readFile preprocessed) | fail s!"frontend failed on {source}"
  let tr := withImports c.tr (importsOf c.tr)
  let atoms := tr.c2cState.atoms
  let .ok before := traceResult options tr | fail s!"backend failed on {source}"
  let .ok p := expand options tr before | fail s!"expansion failed on {source}"
  let marks := if AsmexpandProof.Static.wholeValues before then none else some (AsmexpandProof.Static.marks before)
  let obj ← IO.FS.readBinFile object
  let exe ← IO.FS.readBinFile image
  if mode = "refused" then
    let u : Calls.Image := ⟨names atoms,p,exe⟩
    for id in definedIds p do
      if (u.at 2 id).isNone then fail s!"no function {names atoms id} in {image}"
    if checkImage (names atoms) p exe || (checkImageRun (names atoms) p exe 1000000).isSome then
      fail s!"accepted {image}"
    say s!"{source} {image} refused"
    return
  -- The certificates are right, but the run writes outside of the data.
  if mode = "unsafe" then
    let x ← expect source p marks true true (.writes written)
    unless checkImage (names atoms) p exe do fail s!"rejected certificates of {image}"
    if (x.within (names atoms) exe (x.states.size+1)).isSome then fail s!"accepted the run of {image}"
    say s!"{source} {image} refused for its run"
    return
  if mode = "static" then
    say s!"{source} {image} not run, {← checkStatic (names atoms) p marks exe}"
    return
  let «open» := mode = "print" || mode = "run-print" || mode = "write"
  let guarded := mode = "run" || mode = "run-image" || mode = "run-print" || mode = "write"
  let x ← expect source p marks guarded «open» (if mode = "write" then .writes written else .reads console)
  unless printed x.events == (← IO.FS.readBinFile output).toList.map UInt8.toNat do fail s!"another output of {source}"
  unless (x.result.toNat % 256) == (← IO.FS.readFile status).trimAscii.toString.toNat?.getD 256 do
    fail s!"machine and native status differ for {image}"
  let shown := if «open» then s!" printed {(printed x.events).length} bytes and" else ""
  let shown := if marks.isSome then s!" copies bytes,{shown}" else shown
  let report := s!"{source} {image}{shown} returned {x.result.toInt} in {← checkAlone (names atoms) x exe}"
  if mode = "pair" || mode = "run" then
    -- The check of a pair is about `Asm.exec`, which has a value for bytes
    -- that are defined.
    let (mutations,equivalent) ← checkPair (names atoms) (← expect source p none guarded «open») obj exe
    say s!"{report}, pair: {mutations} rejected, {equivalent} redundant"
  else
    if x.pair (names atoms) obj exe then fail s!"unexpected support by the pair check of {source}"
    -- Then functions exist that obey the contract, and the bytes do run.
    let imports := Image.imports ⟨names atoms,p,exe⟩
    unless (if mode = "write" then composable imports else if imports.any fun y => managing y.name then shareable imports
      else consistent imports) do fail s!"inconsistent imports of {source}"
    say report

def main : List String → IO Unit
  | [] => pure ()
  | mode::source::preprocessed::object::image::status::output::rest => do
      checkFiles mode source preprocessed object image status output
      (← IO.getStdout).flush
      main rest
  | _ => fail "expected groups of mode, source, preprocessed, object, image, status and output"
