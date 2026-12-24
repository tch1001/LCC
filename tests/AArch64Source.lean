/-
  Compiles an unedited C file for AArch64 with the functions of the theorems
  that go from the raw text to expanded assembly or to an executable file.

    aarch64-source (linux|apple) FILE.c [--static] [FLAG ...]
    aarch64-source (linux|apple) FILE.c --elf OUT [--static] [FLAG ...]

  Run it from the project root.

  The flags are -DNAME, -DNAME=VALUE, -funstructured-switch, -fpacked-structs and
  -I DIR; -fstruct-passing and -std=c11 are on. All C files and headers of a
  DIR can be included.

  Prints what the theorems say that the program prints, and returns its exit
  status. The verdict goes to stderr:
    expanded N   Source.compileWith accepts the text for N bytes of stack
    calls, expanded N   the same for Source.compileCalls, as calls have more
                 arguments than the function has parameters
    run, expanded N     Source.compileRun, as the call graph gives no bound for
                 the stack, and a run of the Mach program does
    malloc, run, expanded N   Source.compileHeapRun, for texts that call malloc
    assembly     only Source.compileAsm accepts it, as a builtin function has no
                 expansion proof
    calls, assembly     the same for Source.compileCallsAsm
  "results, " in front of the verdict means that functions return structures.
  Status 125 with a reason means that the text is refused. The external
  functions are those of `console`.

  With --static the text is not evaluated and Source.translate decides. The
  verdict is "translated N", there is no output, and the status is 0.

  With --elf, Source.compileExecutable writes a file for Linux, and the verdict
  is "executable N". The external functions are `putchar` and `exit`. If the
  call graph gives no bound for the stack, N is eight megabytes, and a run of
  the Mach program must show that they are enough. If it does not, the verdict
  is "executable N, if the stack is enough". With --static it is
  Source.translateExecutable, and the verdict is "translated N", or without a
  bound for the stack Source.translateAny, whose theorem has no premise either:
  "translated N, or a fault, margin G" says that the process may end early with
  an access to one of the G bytes below its stack.

  If the text declares `malloc` or `free` without a definition, their code comes
  with the loader, and Source.compileHeapExecutable,
  Source.translateHeapExecutable or Source.translateHeapAny write the file. The
  verdict has ", with malloc": the process may end early where the arena of one
  gigabyte has no room.

  The checked preprocessor gets the headers of tests/preprocess/include, of
  CCOMP_INCLUDE and of the directories given with -I; gcc provides the
  transcript that it checks, and the macros for the sizes and limits of types.
-/
import LCC.AArch64.Integration.SourceExecutable
import LCC.AArch64.Integration.SourceHeapOverflow
import LCC.AArch64.Integration.SourceOverflow
import LCC.Driver.Preprocess
import LCC.Driver.PreprocessEnv

namespace LCC.AArch64.SourceTest
open LCC.AArch64.Integration LCC.Cparser

def budget : Nat := 1000000

/-- For runs of the Mach program. -/
def steps : Nat := 1000000000

/-- `console` with `malloc` and `free`. -/
def consoleHeap : LCC.AArch64.Cparser.CSemantics.Objects.Model :=
  LCC.AArch64.Cparser.CSemantics.Objects.heap console.model

/-- An accepted text comes with the equation that the theorem needs. -/
inductive Verdict [ABI] (opts : FrontendHook.Options) (temps : Bool)
    (env : Preprocess.Env) (name source candidate : String) where
  | refused (why : String)
  /-- `Source.compileWith_correct` applies. -/
  | expanded (N : Int) (c : Capture) (q : Asm.Program) (r : Int32) (t : Trace)
      (_ : Source.compileWith console.model opts [] budget N env name source candidate temps = some (c, q, r, t))
  /-- `Source.compileCalls_correct` applies. -/
  | calls (N : Int) (c : Capture) (q : Asm.Program × Asm.Program) (r : Int32) (t : Trace)
      (_ : Source.compileCalls console.model opts [] budget N env name source candidate temps = some (c, q, r, t))
  /-- `Source.compileRun_correct` applies. -/
  | run (N : Int) (c : Capture) (q : Asm.Program × Asm.Program) (r : Int32) (t : Trace)
      (_ : Source.compileRun console.model opts [] budget steps N env name source candidate temps = some (c, q, r, t))
  /-- `Source.compileHeapRun_correct` applies. -/
  | heap (N : Int) (c : Capture) (q : Asm.Program × Asm.Program) (r : Int32) (t : Trace)
      (_ : Source.compileHeapRun opts [] budget steps N env name source candidate temps = some (c, q, r, t))
  /-- `Source.compileAsm_correct` applies. -/
  | assembly (c : Capture) (q : Asm.Program) (r : Int32) (t : Trace)
      (_ : Source.compileAsm console.model opts [] budget env name source candidate temps = some (c, q, r, t))
  /-- `Source.compileCallsAsm_correct` applies. -/
  | callsAssembly (c : Capture) (q : Asm.Program × Asm.Program) (r : Int32) (t : Trace)
      (_ : Source.compileCallsAsm console.model opts [] budget env name source candidate temps = some (c, q, r, t))

section
open AArch64.Cparser (CSemantics.Objects.names CSemantics.Objects.objects CSemantics.Objects.externals
  CSemantics.Objects.Temp.hide)
open AArch64.Cparser.ElabProof.Objects

def nameOf : Object → String
  | .function d => d.name
  | .variable (.file x) .. => x
  | .variable (.block f _) .. => s!"a static object of {f}"
  | .external x _ => x

def declared : definition → String
  | .DECDEF (ss, []) _ => " ".intercalate <| "a type" :: ss.filterMap fun
      | .SpecType (.Tstruct_union _ x ..) | .SpecType (.Tenum x ..) => x
      | _ => none
  | .DECDEF (_, ns) _ => ", ".intercalate (ns.map fun (n : init_name) => match n with
      | .Init_name (.Name x ..) _ => x)
  | .FUNDEF _ (.Name x ..) .. => x
  | _ => "a definition without a name"

/-- The first declaration, and otherwise the functions and objects, that are
    outside of the fragment of the source semantics. -/
def outside [ABI] (src : List definition) (p : C.program) (temps : Bool) : String :=
  let rec item (T : AArch64.Cparser.ElabProof.Objects.Table) : List definition → String ⊕ AArch64.Cparser.ElabProof.Objects.Table
    | [] => .inr T
    | d :: ds => match T.item d with
      | some T => item T ds
      | none => .inl (declared d)
  match item { scope := builtinScope temps } src with
  | .inl x => x
  | .inr T =>
    let T := T.prune
    let N := numbered src p
    match CSemantics.Objects.names p N with
    | none => "types"
    | some N₀ =>
      let q := if temps then CSemantics.Objects.Temp.hide N₀ p else p
      match CSemantics.Objects.names q N, CSemantics.Objects.objects q with
      | some N, some os =>
        let es := CSemantics.Objects.externals q os
        let W : AArch64.Cparser.ElabProof.Objects.World := ⟨N, N.env, unitLinks (T.objects ++ T.externals) (os ++ es), temps⟩
        let bad := ((T.objects ++ T.externals).zip (os ++ es)).filterMap fun (a, b) =>
          if (checkObject W a b).isSome then none else some (nameOf a)
        if bad.isEmpty then "unit" else ", ".intercalate bad
      | _, _ => "types"
end

/-- Why `Source.read` refuses a text. -/
def reason [ABI] (L : LCC.Integration.Source.Language (Int32 × Trace)) (temps : Bool) (opts : FrontendHook.Options) (env : Preprocess.Env)
    (name source candidate : String) : String :=
  match Preprocess.validate env source candidate with
  | none => "preprocessor"
  | some text => match Parse.parse_string name text with
    | .error _ => "syntax"
    | .ok ast => match capture opts name candidate with
      | none => "front end"
      | some c =>
        if L.validate ast c.typed then "undefined, or a function without a model"
        else "Elab: " ++ outside ast c.typed temps

def stackSize [ABI] (opts : FrontendHook.Options) (s : Pipeline.Source) : Int :=
  (Pipeline.stackSize (pipeline opts []) s).toOption.getD 0

section
open AArch64.Cfrontend.C2CProof.Objects (tr expressions)

partial def parts : C.exp → List C.exp
  | .mk d _ => match d with
    | .EUnop _ a | .ECast _ a => [a]
    | .EBinop _ a b _ => [a, b]
    | .EConditional a b c => [a, b, c]
    | .ECall f as => f :: as
    | _ => []

/-- The innermost expressions that C2C's check does not accept. -/
partial def culprits [ABI] (K : AArch64.Cfrontend.C2CProof.Objects.Scope) (e : C.exp) : List C.exp :=
  if (tr K e).isSome then [] else
    match (parts e).flatMap (culprits K) with
    | [] => [e]
    | es => es

/-- The last part of a constructor's name. -/
def constructorName {α : Type} [Repr α] (x : α) : String :=
  let s := ((toString (repr x)).split fun c => c == ' ' || c == '\n' || c == '(' || c == ')').toList.headD "".toSlice
  (s.toString.splitOn ".").getLastD ""

def describe : C.exp → String
  | .mk d t =>
    (match d with
    | .EVar x => x.name
    | .EUnop op a => s!"{constructorName op} of {type a.etyp}"
    | .EBinop op a b _ => s!"{constructorName op} of {type a.etyp} and {type b.etyp}"
    | .ECall (.mk (.EVar f) _) _ => s!"a call of {f.name}"
    | d => constructorName d) ++ " : " ++ type t
where
  type : C.typ → String
    | .TNamed x _ => x.name
    | .TInt k _ => constructorName k
    | .TPtr t _ => type t ++ " *"
    | t => constructorName t

/-- A call that needs an import of its own. -/
def variadic : C.exp → Bool
  | .mk (.ECall (.mk (.EVar _) (.TFun _ _ true _)) _) _ => true
  | _ => false

/-- Why C2C's check refuses a function. Empty if only the imports for calls
    with variable arguments are missing, which this table does not have. -/
def because [ABI] (T : AArch64.Cfrontend.C2CProof.Objects.Table) (f : C.fundef) : String :=
  match T.vars f.fd_params, T.vars (f.fd_locals.map fun d => (d.id, d.ty)) with
  | some xs, some ys =>
    if !((xs ++ ys).map (·.2.1)).Nodup then "two variables with one name"
    else
      match ((expressions f.fd_body).flatMap (culprits (T.scope (xs ++ ys)))).filter (!variadic ·) with
      | [] => if (expressions f.fd_body).any fun e => !(culprits (T.scope (xs ++ ys)) e).isEmpty
              then "" else "a statement"
      | e :: _ => describe e
  | _, _ => "the type of a variable"
end

section
open AArch64.Cparser.CSemantics (Objects.names Objects.objects Objects.externals Objects.functions Objects.distinct
  Objects.validateObject Objects.objectLiterals)
open AArch64.Cparser.CSemantics.Objects.Temp
open FrontendHook LCC.Cparser.Diagnostics

/-- Where the driver's passes and the normal form of `Objects.Temp` differ. -/
def unlike [ABI] (opts : FrontendHook.Options) (name : String) (c : Capture) : List String := Id.run do
  let .ok (_, d) := Diag.run ((AArch64.Cparser.Elab.elab_file c.parsed).run (elabInput opts.flags name))
    (DiagState.reset { opts.diagnostics with messages := #[] }) | return ["Elab"]
  let .ok (t, _) := traceTransforms opts.flags initialEnvironment.1 c.tr.elabState c.typed d | return ["the passes"]
  let some N := Objects.names c.typed {} | return ["types"]
  let p := hide N c.typed
  let some N := Objects.names p {} | return ["types"]
  let some os := Objects.objects p | return ["definitions"]
  let base : Plan := ⟨top p, true⟩
  let all := os ++ Objects.externals p os
  let mut out := []
  for f in Objects.functions p do
    unless placed N base f do out := s!"the objects of {f.fd_name.name}" :: out
  unless Objects.distinct ((all.map (lowerObject N base)).flatMap Objects.objectLiterals) ==
      Objects.distinct (all.flatMap Objects.objectLiterals) do out := "literals" :: out
  if out != [] then return out.reverse
  unless fits N base p os do return ["functions that are called"]
  let r := lowerProgram N base p
  match Objects.names r {}, Objects.names t.result.program {}, Objects.objects r, Objects.objects t.result.program with
  | some N, some N', some as, some bs =>
    for (a, b) in as.zip bs do
      unless Objects.validateObject N N' a b do out := (match a with
        | .function f => f.fd_name.name
        | .variable x .. | .external x _ => x.name) :: out
    return out.reverse
  | _, _, _, _ => return ["types"]
end

/-- What `linkedPasses` does not accept. -/
def rejected [ABI] (opts : FrontendHook.Options) (temps : Bool) (name : String) (c : Capture) : String :=
  if !unitPasses temps opts name c then
    "C-to-C passes" ++ (if temps then ": " ++ ", ".intercalate (unlike opts name c) else "") else
  let T := Cfrontend.C2CProof.Objects.tableOf c.tr.c2cState c.tr.cAst
    (Cfrontend.C2CProof.Objects.interned c.tr.c2cState.atoms c.tr.cAst)
  let functions := match Cparser.CSemantics.Objects.names c.tr.cAst T.names with
    | none => []
    | some N =>
      let T := { T with names := N }
      c.tr.cAst.filterMap fun g => match g.gdesc with
      | .Gfundef f =>
        if (Cfrontend.C2CProof.Objects.trFun T f).isSome then none
        else match because T f with
          | "" => none
          | why => some s!"{f.fd_name.name}, {why}"
      | _ => none
  "C2C" ++ (if functions.isEmpty then ": the declarations" else ": " ++ "; ".intercalate functions)

/-- The text is evaluated once for all functions. -/
def verdict [ABI] (opts : FrontendHook.Options) (temps : Bool) (env : Preprocess.Env)
    (name source candidate : String) : Verdict opts temps env name source candidate :=
  match h : Source.read (Source.linked console.model temps) opts budget env name source candidate with
  | some (c, r, t) =>
    let N := stackSize opts (Pipeline.source c.tr)
    match h' : compileLinked opts [] name c N temps with
    | some q => .expanded N c q r t (Source.through_iff.mpr ⟨h, h'⟩)
    | none =>
    let N := stackSize opts (wideSource c.tr)
    match h' : compileWide (Pipeline.expanded (pipeline opts []) · N) opts name c temps with
    | some q => .calls N c q r t (Source.through_iff.mpr ⟨h, h'⟩)
    | none =>
    let N := ((Stack.need console.model steps (pipeline opts []) (wideSource c.tr)).getD 0 + 15) / 16 * 16
    match h' : compileRun console.model opts [] name c steps N temps with
    | some q => .run N c q r t (Source.through_iff.mpr ⟨h, h'⟩)
    | none =>
    match h' : compileAsm opts [] name c temps with
    | some q => .assembly c q r t (Source.through_iff.mpr ⟨h, h'⟩)
    | none =>
    match h' : compileWide (Pipeline.compile (pipeline opts [])) opts name c temps with
    | some q => .callsAssembly c q r t (Source.through_iff.mpr ⟨h, h'⟩)
    | none => .refused (rejected opts temps name c)
  | none =>
  match h : Source.read (Source.linked consoleHeap temps) opts budget env name source candidate with
  | some (c, r, t) =>
    let N := ((Stack.need consoleHeap steps (pipeline opts []) (wideSource c.tr)).getD 0 + 15) / 16 * 16
    match h' : compileRun consoleHeap opts [] name c steps N temps (late := false) with
    | some q => .heap N c q r t (by unfold Source.compileHeapRun Source.compileRun; exact Source.through_iff.mpr ⟨h, h'⟩)
    | none => .refused (rejected opts temps name c)
  | none => .refused (reason (Source.linked console.model temps) temps opts env name source candidate)

def megabyte : Nat := 1048576

/-- A file to which `Source.compileExecutable_correct` applies, or
    `Source.compileHeapExecutable_correct` with `heap`. -/
structure File [ABI] (opts : FrontendHook.Options) (temps heap : Bool) (env : Preprocess.Env) (name source candidate : String) where
  stack : Nat
  how : Source.Enough
  capture : Capture
  file : ByteArray
  output : List Int32
  status : Int32
  equation : match heap with
    | false => Source.compileExecutable opts [] budget stack how env name source candidate temps = some (capture, file, output, status)
    | true => Source.compileHeapExecutable opts [] budget stack how env name source candidate temps = some (capture, file, output, status)

/-- The first way to know that the stack is enough. -/
def attempt {α : Type} [ABI] (opts : FrontendHook.Options) (c : Capture) (file : Nat → Source.Enough → Option α) :
    Option α :=
  file (stackSize opts (Source.whole c.tr)).toNat .bound <|> file (8 * megabyte) (.run steps) <|>
    file (8 * megabyte) .assumed

/-- The meaning of the external functions, and the compiler for them. -/
def functions (heap : Bool) : LCC.AArch64.Cparser.CSemantics.Objects.Model := if heap then Source.deviceHeap else device.model

def build [ABI] (heap : Bool) := if heap then Source.buildHeap else Source.build

/-- Does the unit need the code of `malloc` or `free`? -/
def allocates (c : Capture) : Bool := c.tr.csyntax.prog_defs.any fun
  | (_, .Gfun (.External .EF_malloc ..)) | (_, .Gfun (.External .EF_free ..)) => true
  | _ => false

/-- Why `build` gives no file. -/
def missing [ABI] (opts : FrontendHook.Options) (temps heap : Bool) (name : String) (c : Capture) : String :=
  if linkedPasses opts name c temps (Source.whole c.tr).program (late := !heap) then
    match Source.expand (pipeline opts []) (Source.whole c.tr) (8 * megabyte) .assumed with
    | none => "expansion"
    | some q =>
      let missing := (Machine.externals (LCC.Genv.globalenv q)).filterMap fun
        | (_, .EF_external name _) => if name == "putchar" || name == "exit" then none else some name
        | (_, .EF_malloc) => if heap then none else some "malloc"
        | (_, .EF_free) => if heap then none else some "free"
        | _ => some "a builtin function"
      if missing != [] then "functions without code: " ++ ", ".intercalate missing
      else match Machine.load q (Pipeline.symbols (pipeline opts []) (Source.whole c.tr)).alignment Machine.Elf.codeStart (8 * megabyte)
          (if heap then Machine.heapStub else Machine.stub) with
        | none => "loader"
        | some i => match Machine.Elf.write i heap with
          | none => "ELF writer"
          | some f => if Machine.Elf.startable f (8 * megabyte) then "builtin functions" else "address space"
  else rejected opts temps name c

def executable [ABI] (opts : FrontendHook.Options) (temps heap : Bool) (env : Preprocess.Env)
    (name source candidate : String) : Except String (File opts temps heap env name source candidate) :=
  match h : Source.read (Source.linked (functions heap) temps) opts budget env name source candidate with
  | some (c, r, t) =>
    match h' : outcome r t with
    | some (output, status) =>
      let file (N : Nat) (how : Source.Enough) : Option (File opts temps heap env name source candidate) :=
        match h'' : build heap opts [] name N how temps c with
        | some f => some ⟨N, how, c, f, output, status, by
            have := (Source.through_iff (stage := build heap opts [] name N how temps)).mpr ⟨h, h''⟩
            cases heap
            · simp only [functions, build, Bool.false_eq_true, if_false] at this
              simp [Source.compileExecutable, this, h']
            · simp only [functions, build, if_true] at this
              simp [Source.compileHeapExecutable, this, h']⟩
        | none => none
      match attempt opts c file with
      | some x => .ok x
      | none => .error (missing opts temps heap name c)
    | none => .error "events"
  | none => .error (reason (Source.linked (functions heap) temps) temps opts env name source candidate)

/-- How a text becomes a file without a run. -/
inductive Route where
  /-- `Source.translateExecutable_correct`: the stack has a static bound. -/
  | bound
  /-- `Source.translateAny_correct`, for a stack of any size. -/
  | any (margin : Nat)
  /-- `Source.translateHeapExecutable_correct`, with `malloc` and `free`. -/
  | heap
  /-- `Source.translateHeapAny_correct`, with both. -/
  | anyHeap (margin : Nat)

structure Static [ABI] (opts : FrontendHook.Options) (temps : Bool) (env : Preprocess.Env) (name source candidate : String) where
  stack : Nat
  route : Route
  capture : Capture
  file : ByteArray
  equation : match route with
    | .bound => Source.translateExecutable opts [] stack .bound env name source candidate temps = some (capture, file)
    | .any G => Source.translateAny opts [] stack env name source candidate temps = some (capture, file, G)
    | .heap => Source.translateHeapExecutable opts [] stack .bound env name source candidate temps = some (capture, file)
    | .anyHeap G => Source.translateHeapAny opts [] stack env name source candidate temps = some (capture, file, G)

def translated [ABI] (opts : FrontendHook.Options) (temps : Bool) (env : Preprocess.Env)
    (name source candidate : String) : Except String (Static opts temps env name source candidate) :=
  match h : Source.scan (Source.linked .none temps) opts env name source candidate with
  | some c =>
    let N := (stackSize opts (Source.whole c.tr)).toNat
    if allocates c then
      match h' : Source.buildHeap opts [] name N .bound temps c with
      | some f => .ok ⟨N, .heap, c, f, by simp [Source.translateHeapExecutable, h, h']⟩
      | none =>
      match h' : Source.buildHeapAny opts [] name (8 * megabyte) temps c with
      | some (f, G) => .ok ⟨8 * megabyte, .anyHeap G, c, f, by simp [Source.translateHeapAny, h, h']⟩
      | none => .error (missing opts temps true name c)
    else
    match h' : Source.build opts [] name N .bound temps c with
    | some f => .ok ⟨N, .bound, c, f, by simp [Source.translateExecutable, h, h']⟩
    | none =>
    match h' : Source.buildAny opts [] name (8 * megabyte) temps c with
    | some (f, G) => .ok ⟨8 * megabyte, .any G, c, f, by simp [Source.translateAny, h, h']⟩
    | none => .error (missing opts temps false name c)
  | none => .error (reason (Source.linked .none temps) temps opts env name source candidate)

/-- `Source.translate_correct` applies. -/
structure Translated [ABI] (opts : FrontendHook.Options) (temps : Bool) (env : Preprocess.Env) (name source candidate : String) where
  stack : Int
  capture : Capture
  code : Asm.Program × Asm.Program
  equation : Source.translate opts [] stack env name source candidate temps = some (capture, code)

def translatedText [ABI] (opts : FrontendHook.Options) (temps : Bool) (env : Preprocess.Env)
    (name source candidate : String) : Except String (Translated opts temps env name source candidate) :=
  match h : Source.scan (Source.linked .none temps) opts env name source candidate with
  | some c =>
    let N := stackSize opts (wideSource c.tr)
    match h' : compileWide (Pipeline.expanded (pipeline opts []) · N) opts name c temps with
    | some q => .ok ⟨N, c, q, by simp [Source.translate, h, h']⟩
    | none => .error <|
      if (compileWide (Pipeline.unbounded (pipeline opts [])) opts name c temps).isSome then "no static bound for the stack"
      else if (compileWide (Pipeline.compile (pipeline opts [])) opts name c temps).isSome then "expansion"
      else rejected opts temps name c
  | none => .error (reason (Source.linked .none temps) temps opts env name source candidate)

def printed (t : Trace) : ByteArray :=
  (Cparser.CSemantics.Objects.Console.printed t).foldl (fun a n => a.push (.ofNat n)) .empty

/-- A flag in the options of the compiler and in the initial macros. -/
def flag (env : Preprocess.Env) (flags : Clflags) (f : String) :
    IO (Preprocess.Env × Clflags) := do
  match f with
  | "-fstruct-passing" | "-std=c11" => return (env, flags)
  | "-funstructured-switch" => return (env, { flags with option_funstructured_switch := true })
  | "-fpacked-structs" => return (env, { flags with option_fpacked_structs := true })
  | f =>
    let (name, value) ← match (f.drop 2).toString.splitOn "=" with
      | [name] => pure (name, "1")
      | [name, value] => pure (name, value)
      | _ => throw (.userError s!"unknown flag {f}")
    unless f.startsWith "-D" do throw (.userError s!"unknown flag {f}")
    let env := match value.toNat? with
      | some n => { env with predefined := env.predefined ++ [(name, n)] }
      | none => { env with aliases := env.aliases ++ [(name, value)] }
    return (env, { flags with prepro_options := f :: flags.prepro_options })

/-- The files of a directory, under the names with which they are included, and
    the headers of the directory above, each with its path and text. -/
def included (dir : String) : IO (List (String × String × String)) := do
  let mut headers := []
  for entry in ← System.FilePath.readDir (dir ++ "/..") do
    if entry.fileName.endsWith ".h" then
      headers := (s!"\"../{entry.fileName}\"", entry.path.toString, ← LCC.Driver.Preprocess.readText entry.path) :: headers
  for entry in ← System.FilePath.readDir dir do
    if entry.fileName.endsWith ".c" || entry.fileName.endsWith ".h" then
      let file := (entry.path.toString, ← LCC.Driver.Preprocess.readText entry.path)
      headers := (s!"\"{entry.path}\"", file) :: (s!"\"{entry.fileName}\"", file) :: (s!"<{entry.fileName}>", file) :: headers
  return headers

/-- Macros of gcc about the data model, which AArch64 Linux shares with the
    machine that runs gcc. -/
def dataModel (line : String) : Bool :=
  match line.splitOn " " with
  | "#define" :: name :: _ =>
    !["__WCHAR", "__WINT", "__LDBL", "__FLT64X", "__FLT128", "__BFLT16", "__DECIMAL_DIG", "__SIZEOF_WCHAR",
        "__SIZEOF_WINT", "__SIZEOF_LONG_DOUBLE", "__SIZEOF_FLOAT128", "__SIZEOF_FLOAT80"].any (name.startsWith ·) &&
      (["__SIZEOF_", "__ORDER_", "__BYTE_ORDER_"].any (name.startsWith ·) ||
        ["_MAX__", "_MIN__", "_TYPE__", "_WIDTH__", "_DIG__", "_EPSILON__"].any (name.endsWith ·) ||
        ["__CHAR_BIT__", "__LP64__", "_LP64"].contains name)
  | _ => false

/-- Options with an argument: directories, and the executable file. -/
def options : List String → List String × Option String × List String
  | "-I" :: dir :: rest => let (dirs, out, rest) := options rest; (dir :: dirs, out, rest)
  | "--elf" :: out :: rest => let (dirs, _, rest) := options rest; (dirs, some out, rest)
  | f :: rest => let (dirs, out, rest) := options rest; (dirs, out, f :: rest)
  | [] => ([], none, [])

def main (args : List String) : IO UInt32 := do
  let target :: path :: rest := args
    | throw (.userError "usage: aarch64-source (linux|apple) FILE.c [--elf OUT] [FLAG ...]")
  let (dirs, out, rest) := options rest
  let static := rest.contains "--static"
  let rest := rest.filter (· != "--static")
  let (abi, wchar) ← match target with
    | "linux" => pure (Archi.AbiKind.AAPCS64, "unsigned")
    | "apple" => pure (Archi.AbiKind.Apple, "int")
    | _ => throw (.userError s!"unknown ABI {target}")
  let runtime := (← IO.getEnv "CCOMP_INCLUDE").getD "../runtime/include"
  let fixtures := "tests/preprocess/include"
  let standard := ((← included fixtures) ++ (← included runtime)).filter (·.1.startsWith "<")
  let files := (← dirs.mapM included).flatten ++ standard
  let env : Preprocess.Env :=
    { headers := files.map fun (key, _, text) => (key, text)
      file := some path
      paths := files.map fun (key, name, _) => (key, name)
      predefined := [("__STDC__", 1), ("__STDC_HOSTED__", 1), ("__STDC_VERSION__", 201112), ("__COMPCERT__", 1),
        ("__aarch64__", 1)]
      aliases := [("__COMPCERT_WCHAR_TYPE__", wchar)] }
  let flags : Clflags :=
    { use_standard_headers := false, option_std := "c11", option_fstruct_passing := true
      prepro_options := ("-D__aarch64__=1" :: "-nostdinc" :: (dirs ++ [fixtures, runtime]).map ("-I" ++ ·)).reverse }
  let (env, flags) ← rest.foldlM (fun (env, flags) f => flag env flags f) (env, flags)
  let command := (LCC.Frontend.preprocess_command LCC.Configuration.defaultConfig flags path).map fun a =>
    if a.startsWith "-D__COMPCERT_WCHAR_TYPE__=" then "-D__COMPCERT_WCHAR_TYPE__=" ++ wchar else a
  let cmd :: args := command | throw (.userError "empty preprocessing command")
  let candidate := (← IO.Process.output { cmd, args := args.toArray }).stdout
  let host := (← IO.Process.output { cmd, args := (args.dropLast ++ ["-dM", "-x", "c", "/dev/null"]).toArray }).stdout
  let some macros := Preprocess.definitions ("\n".intercalate ((host.splitOn "\n").filter dataModel) ++ "\n")
    | throw (.userError "a predefined macro is not supported")
  let env := { env with macros, fuel := 1000000 }
  let source ← LCC.Driver.Preprocess.readText path
  let _ : ABI := ⟨abi⟩
  let accept (what : String) (r : Int32) (output : ByteArray) : IO UInt32 := do
    (← IO.getStdout).write output
    IO.eprintln what
    return r.toNat.toUInt32 % 256
  let refuse (why : String) : IO UInt32 := do
    IO.eprintln s!"refused: {why}"
    return 125
  let premise (how : Source.Enough) := match how with
    | .assumed => ", if the stack is enough"
    | _ => ""
  let opts : FrontendHook.Options := { flags }
  if let some out := out then
    if static then
      let write {temps} (x : Static opts temps env path source candidate) : IO UInt32 := do
        IO.FS.writeBinFile out x.file
        match x.route with
        | .bound => accept s!"translated {x.stack}" 0 .empty
        | .any G => accept s!"translated {x.stack}, or a fault, margin {G}" 0 .empty
        | .heap => accept s!"translated {x.stack}, with malloc" 0 .empty
        | .anyHeap G => accept s!"translated {x.stack}, with malloc, or a fault, margin {G}" 0 .empty
      match translated opts false env path source candidate with
      | .ok x => write x
      | .error _ =>
      match translated opts true env path source candidate with
      | .ok x => write x
      | .error why => refuse why
    else
      let write {temps heap} (x : File opts temps heap env path source candidate) : IO UInt32 := do
        IO.FS.writeBinFile out x.file
        accept s!"executable {x.stack}{premise x.how}{if heap then ", with malloc" else ""}" x.status
          (x.output.foldl (fun a n => a.push (.ofNat n.toNat)) .empty)
      let ways := [(false, false), (true, false), (false, true), (true, true)]
      let mut why := []
      for (temps, heap) in ways do
        match executable opts temps heap env path source candidate with
        | .ok x => return ← write x
        | .error e => why := why ++ [e]
      refuse (why[1]?.getD "")
  else if static then
    let done {temps} (x : Translated opts temps env path source candidate) : IO UInt32 :=
      accept s!"translated {x.stack}" 0 .empty
    match translatedText opts false env path source candidate with
    | .ok x => done x
    | .error _ =>
    match translatedText opts true env path source candidate with
    | .ok x => done x
    | .error why => refuse why
  else
    let show_ {temps} (v : Verdict opts temps env path source candidate) : IO UInt32 :=
      let results := if temps then "results, " else ""
      match v with
      | .refused why => refuse why
      | .expanded N _ _ r t _ => accept s!"{results}expanded {N}" r (printed t)
      | .calls N _ _ r t _ => accept s!"{results}calls, expanded {N}" r (printed t)
      | .run N _ _ r t _ => accept s!"{results}run, expanded {N}" r (printed t)
      | .heap N _ _ r t _ => accept s!"{results}malloc, run, expanded {N}" r (printed t)
      | .assembly _ _ r t _ => accept s!"{results}assembly" r (printed t)
      | .callsAssembly _ _ r t _ => accept s!"{results}calls, assembly" r (printed t)
    match verdict opts false env path source candidate with
    | .refused _ => show_ (verdict opts true env path source candidate)
    | v => show_ v

end LCC.AArch64.SourceTest

def main := LCC.AArch64.SourceTest.main
