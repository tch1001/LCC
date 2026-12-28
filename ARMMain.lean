/-
  Entry point of `lcc-arm`, which compiles one preprocessed C file to GNU
  assembly for 32-bit ARM:

    lcc-arm [-target MODEL-ABI] [-marm|-mthumb] [-stack BYTES] [-fallback] [option ...]
            FILE.i [-o FILE.s]
    lcc-arm -static [-target MODEL-ABI] [-stack BYTES] [option ...] FILE.i ... -o FILE

  With -static the output is an executable for Linux. Several files are
  compiled one by one and linked; then -stack is needed.

  MODEL is one of armv6, armv6t2, armv7a, armv7r, armv7m and their big-endian
  forms armebv6, ...; ABI is eabi or eabihf. The default is armv7a-eabihf.
  With -stack the program must be complete and without recursion, and is
  accepted only if BYTES of stack are enough (`ExpandedC.build_backward`);
  otherwise the theorem is `ExpandedC.compile_backward`, whose premise
  `Runnable` is not checked. A file outside of the verified expansion, such as
  one that defines a variadic function, is refused. With -fallback it is
  compiled with a warning: `AsmC.compile_backward` holds, which ends before
  the expansion of pseudo-instructions, as the theorem of CompCert does.
  With -static the program must be complete, little-endian and in ARM state,
  and use nothing from outside but CompCert's functions for 64-bit integers,
  `putchar` and `getchar`, whose code is part of the compiler. No assembler or
  linker is used, and `Pipeline.hosted_correct` says that the process behaves
  as C allows, with the bytes that it writes and reads as events;
  `Pipeline.Units.hosted_correct` for several files. Without -stack, 1 MiB
  is assumed to be enough (`hosted_runnable`).
  The other options are the -f options of ccomp.
  The front end, the printer and this driver are not verified.
-/
import LCC.ARM.Machine.HostedExecutable

namespace LCC.ARM.Main

def configOf (name : String) (thumb : Option Bool) : Option Config := do
  let [model, abi] := name.splitOn "-" | none
  let abi ← match abi with
    | "eabi" => some Target.ArmAbi.eabi
    | "eabihf" | "linux" => some .hardfloat
    | _ => none
  let (big, model) := if model.startsWith "armeb" then (true, "arm" ++ (model.drop 5).toString) else (false, model)
  let model ← match model with
    | "armv6" => some Target.ArmModel.armv6
    | "armv6t2" => some .armv6t2
    | "armv7a" | "arm" => some .armv7a
    | "armv7r" => some .armv7r
    | "armv7m" => some .armv7m
    | _ => none
  Config.ofTarget (.arm model big abi) thumb

structure Arguments where
  target : String := "armv7a-eabihf"
  thumb : Option Bool := none
  stack : Option Int := none
  fallback : Bool := false
  static : Bool := false
  inputs : List String := []
  output : Option String := none
  flags : Clflags := Clflags.defaultFlags

/-- The switches that change the generated code. -/
def flag (f : Clflags) : String → Option Clflags
  | "-fstruct-passing" => some { f with option_fstruct_passing := true }
  | "-fno-struct-passing" => some { f with option_fstruct_passing := false }
  | "-fpacked-structs" => some { f with option_fpacked_structs := true }
  | "-funstructured-switch" => some { f with option_funstructured_switch := true }
  | "-flongdouble" => some { f with option_flongdouble := true }
  | "-fno-unprototyped" => some { f with option_funprototyped := false }
  | "-finline-asm" => some { f with option_finline_asm := true }
  | "-fno-tailcalls" => some { f with option_ftailcalls := false }
  | "-fno-if-conversion" => some { f with option_fifconversion := false }
  | "-Obranchless" => some { f with option_Obranchless := true }
  | "-fno-inline" => some { f with option_finline := false }
  | "-fno-common" => some { f with option_fcommon := false }
  | "-fcommon" => some { f with option_fcommon := true }
  | "-Os" => some { f with option_Osize := true }
  | "-fall" => some { f with option_fstruct_passing := true, option_fpacked_structs := true,
                             option_funstructured_switch := true, option_finline_asm := true }
  | _ => none

def arguments (a : Arguments) : List String → Except String Arguments
  | [] => .ok a
  | "-target" :: t :: rest => arguments { a with target := t } rest
  | "-mthumb" :: rest => arguments { a with thumb := some true } rest
  | "-marm" :: rest => arguments { a with thumb := some false } rest
  | "-stack" :: n :: rest => match n.toNat? with
    | some n => arguments { a with stack := some n } rest
    | none => .error "-stack needs a number of bytes"
  | "-static" :: rest => arguments { a with static := true } rest
  | "-fallback" :: rest => arguments { a with fallback := true } rest
  | "-o" :: file :: rest => arguments { a with output := some file } rest
  | arg :: rest =>
    if arg.startsWith "-" then match flag a.flags arg with
      | some flags => arguments { a with flags := flags } rest
      | none => .error s!"unknown option {arg}"
    else arguments { a with inputs := a.inputs ++ [arg] } rest

def fail (message : String) : IO UInt32 := do
  IO.eprintln s!"lcc-arm: error: {message}"
  return 2

def write (file : String) (contents : ByteArray) : IO Unit := do
  IO.FS.writeBinFile file contents
  IO.setAccessRights file ⟨⟨true, true, true⟩, ⟨true, false, true⟩, ⟨true, false, true⟩⟩

def settledWarning : String :=
  "the volatile global variables are ordinary memory in the executable, and the theorem is about the program without the qualifier on them"

/-- An executable cannot have a stack of this size. The pipeline refuses it
    with a message about something else, so the reason is added. -/
def stackHint (stack : Option Int) (e : String) : String :=
  match stack with
  | some n => if n % 8 = 0 ∧ n < 2 ^ 32 then e else s!"{e} (the bytes of -stack must be a multiple of 8 below 2^32)"
  | none => e

/-- Write an executable. -/
def executable (a : Arguments) (o : Pipeline.Options) (input : String) (unit : Pipeline.Source o.cfg) : IO UInt32 := do
  let some file := a.output | fail "-static needs an output file"
  let size := (a.stack.getD 0x100000).toNat
  let made ← match Pipeline.hostedExecutable o size a.stack.isSome unit with
    | .ok contents => pure (.ok contents)
    | .error e =>
      -- A process has no devices among its variables.
      if unit.unsettled then
        match Pipeline.hostedExecutable o size a.stack.isSome unit.settled with
        | .ok contents =>
          IO.eprintln s!"lcc-arm: warning: {input}: {settledWarning}"
          pure (.ok contents)
        | .error e => pure (.error e)
      else pure (Except.error e)
  match made with
  | .error e => fail s!"{input}: {stackHint a.stack e}"
  | .ok contents =>
    if a.stack.isNone then
      IO.eprintln s!"lcc-arm: warning: {input}: {size} bytes of stack are assumed to be enough"
    write file contents
    return 0

/-- Write an executable from several files. -/
def executableUnits (a : Arguments) (o : Pipeline.Options) (inputs : List String) : IO UInt32 := do
  let some file := a.output | fail "-static needs an output file"
  let some size := a.stack | fail "several files need -stack"
  let texts ← inputs.mapM fun (input : String) => return (input, ← IO.FS.readFile input)
  match Pipeline.Units.parseAll o {} texts with
  | .error lines =>
    lines.forM IO.eprintln
    return 2
  | .ok ([], _) => fail "no input file"
  | .ok (unit :: units, warnings) =>
    warnings.forM IO.eprintln
    let all := Pipeline.Units.add unit units
    match Pipeline.Units.hostedExecutable o size.toNat all with
    | .ok contents =>
      write file contents
      return 0
    | .error e =>
      if !all.unsettled then return ← fail (stackHint a.stack e)
      match Pipeline.Units.hostedExecutable o size.toNat all.settled with
      | .error e => fail (stackHint a.stack e)
      | .ok contents =>
        IO.eprintln s!"lcc-arm: warning: {settledWarning}"
        write file contents
        return 0

def main (argv : List String) : IO UInt32 := do
  let a ← match arguments {} argv with
    | .ok a => pure a
    | .error e => return ← fail e
  let input :: more := a.inputs | fail "no input file"
  let some cfg := configOf a.target a.thumb | fail s!"unsupported target {a.target}"
  let o : Pipeline.Options := { cfg, flags := a.flags }
  if !more.isEmpty then
    if a.static then return ← executableUnits a o a.inputs
    else return ← fail "more than one input file"
  match Pipeline.parse o input (← IO.FS.readFile input) with
  | .error lines =>
    lines.forM IO.eprintln
    return 2
  | .ok (unit, warnings) =>
    warnings.forM IO.eprintln
    if a.static then return ← executable a o input unit
    match Pipeline.run o a.stack a.fallback unit with
    | .error e => fail s!"{input}: {e}"
    | .ok out =>
      if let some e := out.unverified then
        IO.eprintln s!"lcc-arm: warning: {input}: the expansion is not verified: {e}"
      match a.output with
      | some file => IO.FS.writeFile file out.text
      | none => IO.print out.text
      return 0

end LCC.ARM.Main

def main := LCC.ARM.Main.main
