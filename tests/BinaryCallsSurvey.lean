/- Which check refuses an image. For each source with its preprocessed text
   and linked images this prints one line per image: whether the static
   check of the image accepts it, and if not, the first check that fails or
   the lines whose conditions a run of the Asm has to show, by class. The
   answers of the checkers themselves are printed too, so that the classes
   are read off the checkers and not off this file. Nothing is run.
   usage: BinaryCallsSurvey [-lines] (SOURCE PREPROCESSED IMAGE)...
   Best compiled with tests/lean-native.sh, see tests/binary-survey.sh. -/
import LCC.X86.Binary.Check
import LCC.X86.Binary.Calls.ImageExternal
import LCC.Driver.Integration.ObjectWide
import LCC.Driver.Integration.ObjectStatic

open LCC LCC.Binary LCC.Binary.Calls LCC.Integration

private def say (msg : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn msg
  out.flush

/-- The options in the source, as for the driver in the script. -/
private def options (text : String) : Pipeline.Options :=
  let line := ((text.splitOn "\n").find? fun l => (l.splitOn "// FLAGS:").length > 1).getD ""
  let has (o : String) : Bool := (line.splitOn o).length > 1
  { flags := { Clflags.defaultFlags with
      option_fstruct_passing := has "-fstruct-passing"
      option_fpacked_structs := has "-fpacked-structs"
      option_funstructured_switch := has "-funstructured-switch" } }

private def short (i : Asm.Instruction) : String :=
  let s := (toString (repr i)).replace "\n" " "
  let s := (s.splitOn "LCC.Asm.Instruction.").foldl (· ++ ·) ""
  (s.splitOn "  ").foldl (fun a b => if b.isEmpty then a else if a.isEmpty then b else a ++ " " ++ b) ""

/-- Where the address of an access comes from, as far as the certificate
    says: only clean registers, the stack pointer with an index, or others. -/
private def placeOf (A : Abs) (a : Asm.Addrmode) : String :=
  match a with
  | .Addrmode _ _ (.inr _) => "symbol"
  | .Addrmode b x (.inl _) =>
    let rs := b.toList ++ x.toList.map Prod.fst
    let unknown := rs.filter fun r => decide (num r ∉ A.clean)
    if unknown.isEmpty then "clean"
    else if b = some .RSP then "frame with an index"
    else if x.isSome then "pointer with an index"
    else "pointer"

/-- The class of a guarded line. -/
private def guardClass (A : Abs) (l : Line) (next : Option Asm.Instruction) : String :=
  if l.mark then "copy of bytes through an unknown address"
  else match access l.instr with
  | some (.load _ _,a) => s!"load through a {placeOf A a}"
  | some (.store r ch,a) =>
    if placeOf A a = "clean" then
      (if small ch then "store" else if num r ∈ A.clean then "store" else "store of a possible stack address to a variable")
    else s!"store through a {placeOf A a}"
  | none =>
    match accessV l.instr with
    | some (load,_,_,a) => s!"{if load then "load" else "store"} of a float through a {placeOf A a}"
    | none =>
      if (indirect l.instr).isSome then "call through a register"
      else if (strings l.instr).isSome then "string move"
      else if narrows (some A) l.instr next then "index of a jump table"
      else if (scalars l.instr).isEmpty then "other" else "comparison or difference of addresses"

/-- The first line of a function which its certificate does not support. -/
private def firstBad (T : List Fn) (V : List Var) (f : Fn) : Option String :=
  if !f.flows 0 (.entry f.given f.brief f.wide) 0 then some "entry facts" else
  f.lines.zipIdx.findSome? fun l =>
    match l.1.abs with
    | none => none
    | some A =>
      if !decide A.Formed then some s!"line {l.2}: facts not formed at {short l.1.instr}"
      else
        let ok := if l.1.mark then
            match f.lines[l.2+1]? with
            | some l' => certifyPair V f l.2 A l.1.pc l.1.guard l.1.emits l.1.instr l'.instr
            | none => false
          else certify T V f l.2 A l.1
        if ok then none else
          -- Would it pass as a guarded line?
          let guarded := !l.1.mark && certify T V f l.2 A { l.1 with guard := true }
          let decoded := (f.fetch l.1.pc).isSome
          let lowered := (lower l.1.instr).isSome || (access l.1.instr).isSome || (accessV l.1.instr).isSome ||
            (control l.1.instr).isSome || (pooled l.1.instr).isSome || (strings l.1.instr).isSome ||
            (match l.1.instr with | .Pjmptbl .. | .Pleaq .. | .Pmov_rs .. => true | _ => false)
          let why := if !lowered then "instruction without a machine form"
            else if !decoded then "bytes do not decode"
            else if guarded then "needs a guard that was not proposed"
            else match access l.1.instr, indirect l.1.instr with
              | some (.store r ch,a), _ =>
                if placeOf A a = "clean" && !small ch && num r ∉ A.clean then "store of a possible stack address to a variable"
                else "store"
              | _, some (r,_) => if num r ∈ A.clean then "call through a register" else "call through a register that is not clean"
              | _, _ => "not certified"
          some s!"line {l.2}: {why}: {short l.1.instr}"

/-- The conjunct of `certified` that fails. -/
private def whyUncertified (nm : Ident → String) (p : Asm.program) (T : List Fn) (V : List Var) : String :=
  if !decide ((T.map Fn.block).Nodup ∧ (V.map Var.block).Nodup) then "blocks repeat" else
  match T.findSome? fun f => (firstBad T V f).map fun s => s!"{nm f.id} {s}" with
  | some s => s
  | none =>
    if !(V.all fun v => decide (contents (named T V) v.init = some v.pieces)) then "initializer of a variable" else
    if !(T.any fun f => decide (f.id = p.prog_main ∧ f.args = 0 ∧ rsp ∉ f.given ∧ f.brief = [] ∧ f.wide = [])) then "main takes arguments" else
    "layout of functions, constants or variables"

private def count (xs : List String) : List (String × Nat) :=
  xs.foldl (fun acc x => match acc.find? (·.1 == x) with
    | some _ => acc.map fun y => if y.1 == x then (y.1,y.2+1) else y
    | none => acc ++ [(x,1)]) []

/-- The verdict for one image, and the guarded lines if wanted. -/
private def survey (nm : Ident → String) (p : Asm.program) (marks : Option AsmexpandProof.Raw.Marks) (exe : ByteArray) :
    String × List String :=
  let H := marks.getD AsmexpandProof.Raw.nowhere
  let u : Calls.Image := ⟨nm,p,exe⟩
  let accepted := match marks with | some H => checkImageRaw H nm p exe | none => checkImage nm p exe
  if accepted then (if marks.isSome then "static\twith copies of bytes" else "static\t",[]) else
  if !decide (Elf.Header exe true) then ("refused\tELF header",[]) else
  if !decide (Loadable exe) then ("refused\tsegments",[]) else
  if !decide (Image.Shape nm p) then ("refused\tshape of the program: main or names",[]) else
  let table := markTable p H
  let merged := u.merged
  let ps := proposals p (marked table)
  let fs : List (Ident × Option Fn) := (definedIds p).map fun id =>
    (id,(u.describe H (!merged.isEmpty) ps ⟨u.imports,rfl⟩ ⟨u.pool,rfl⟩ id).map (·.val))
  match fs.find? fun x => x.2.isNone with
  | some (id,_) =>
    let why := if (u.at 2 id).isNone then "no symbol in an executable segment" else "position or relocation of the code"
    (s!"refused\tfunction {nm id}: {why}",[])
  | none =>
  let vs : List (Ident × Option Var) := (ownIds p).map fun id => (id,(u.allocate merged id).map (·.val))
  match vs.find? fun x => x.2.isNone with
  | some (id,_) =>
    let volatile := match (Genv.find_symbol (Genv.globalenv p) id).bind (Genv.find_var_info (Genv.globalenv p)) with
      | some x => x.gvar_volatile
      | none => false
    (s!"refused\tvariable {nm id}: {if volatile then "volatile" else if (u.at 1 id).isNone then "no symbol" else "contents or relocation"}",[])
  | none =>
  let T := fs.filterMap Prod.snd
  let V := vs.filterMap Prod.snd
  if !certified p T V then (s!"refused\t{whyUncertified nm p T V}",[]) else
  let helpers := (T.head?.map fun f => f.imports.filterMap fun x => x.helper.map fun _ => x.name).getD []
  let lines := T.flatMap fun f => f.lines.zipIdx.filterMap fun l =>
    match l.1.abs with
    | some A => if l.1.guard || (l.1.mark && marks.isNone) then
        some (guardClass A l.1 (f.lines[l.2+1]?.map Line.instr),
          s!"{nm f.id}+{l.2}: {short l.1.instr} [clean {A.clean} plain {A.plain} frame {A.frame} area {A.area.1}-{A.area.2} ranges {A.wide} given {f.given}]") else none
    | none => none
  let classes := (count (lines.map Prod.fst)).map fun x => s!"{x.2} {x.1}"
  let classes := if helpers.isEmpty then classes else classes ++ [s!"code of {", ".intercalate helpers}"]
  (s!"run\t{"; ".intercalate classes}",lines.map fun x => s!"  {x.1}: {x.2}")

private def one (detail : Bool) (source preprocessed image : String) : IO Unit := do
  let text ← IO.FS.readFile source
  let options := options text
  let model := if image.endsWith "-no-pie" then "no-pie" else "pie"
  let some c := capture options source (← IO.FS.readFile preprocessed)
    | say s!"{source}\t{model}\trefused\tfront end"
  let tr := withImports c.tr (importsOf c.tr)
  let atoms := tr.c2cState.atoms
  let .ok before := traceResult options tr | say s!"{source}\t{model}\trefused\tback end"
  let .ok p := expand options tr before | say s!"{source}\t{model}\trefused\texpansion"
  let marks := if AsmexpandProof.Static.wholeValues before then none else some (AsmexpandProof.Static.marks before)
  let exe ← IO.FS.readBinFile image
  let (verdict,lines) := survey (names atoms) p marks exe
  say s!"{source}\t{model}\t{verdict}"
  if detail then for l in lines do say l

partial def loop (detail : Bool) : List String → IO Unit
  | source :: preprocessed :: image :: rest => do
    one detail source preprocessed image
    loop detail rest
  | _ => pure ()

def main : List String → IO Unit
  | "-lines" :: rest => loop true rest
  | rest => loop false rest
