/-
  Compiles a preprocessed C file with the verified AArch64 pipeline and
  executes the resulting assembly code in the semantics of Asm.v.

    aarch64-run (linux|apple) [front-end options] FILE.i

  With `-coverage` after the ABI it prints instead whether the theorems of
  ExpandedCompiler apply to the program, down to expanded assembly.

  The standard output and the exit status are those of the C program.
  Internal steps are those of `Asm.advance`, which is proved equal to the
  transition relation. The harness itself, that is the C library functions
  below and the loop, is test code without a proof. Status 125 means that
  the compiler rejected the program, 123 that the code got stuck.
-/
import LCC.AArch64.AsmRun
import LCC.AArch64.ExpandedCompiler
import LCC.AArch64.Pipeline
import LCC.Driver.Interp

namespace LCC.AArch64.RunC
open Asm

/-! ## Registers

  `Asm.set` represents a register file as a chain of closures, and compiled
  code evaluates the values stored by `nextinstr` or `compare_int` at each
  read. The loop therefore tabulates the registers after each step. The
  compiler must not move the tabulation into a closure, hence `noinline` and
  the function on states. -/

def index : Preg → Nat
  | .IR r => r.ctorIdx
  | .FR r => 31 + r.ctorIdx
  | .CR r => 63 + r.ctorIdx
  | .SP => 67
  | .PC => 68

def registers : Array Preg := .mk <|
  [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15, .X16,
    .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29, .X30].map .IR ++
  [.D0, .D1, .D2, .D3, .D4, .D5, .D6, .D7, .D8, .D9, .D10, .D11, .D12, .D13, .D14, .D15, .D16,
    .D17, .D18, .D19, .D20, .D21, .D22, .D23, .D24, .D25, .D26, .D27, .D28, .D29, .D30,
    .D31].map .FR ++ [.CR .CN, .CR .CZ, .CR .CC, .CR .CV, .SP, .PC]

@[noinline] def fromTable (table : Array Val) : Regset := fun r => table.getD (index r) .Vundef

@[noinline] def tabulate (rs : Regset) : Array Val := registers.map rs

theorem fromTable_tabulate (rs : Regset) : fromTable (tabulate rs) = rs := by
  funext r
  have h : registers[index r]? = some r := by
    rcases r with r | r | r | _ | _ <;> (try cases r) <;> rfl
  simp [fromTable, tabulate, h]

@[noinline] def compact : State → State
  | .State rs m => .State (fromTable (tabulate rs)) m

theorem compact_eq (s : State) : compact s = s := by
  cases s
  simp [compact, fromTable_tabulate]

/-! ## C library -/

abbrev Args := List Val

structure Machine where
  kind : Archi.AbiKind
  genv : Genv
  rel : Relocation
  /-- The devices behind volatile variables. In CompCert's memory these
      variables cannot be accessed: each access is an event. -/
  devices : IO.Ref Mem

inductive Outcome where
  | exit (status : UInt32)
  | stuck (why : String)

def readString (m : Mem) (b : Block) (ofs : Ptrofs) : Option String :=
  Interp.extract_string 1000000 m b ofs

def writeBytes (s : String) : IO Unit := do
  (← IO.getStdout).write (s.toList.foldl (fun a c => a.push c.toUInt8) .empty)

def float1 (f : _root_.Float → _root_.Float) (v : LCC.Float) : Val :=
  .Vfloat (LCC.Float.of_bits (I64.repr (f (.ofBits (.ofNat (LCC.Float.to_bits v).toNat))).toBits.toNat))

/-- The memory that an access marked as volatile goes to. -/
def accessed (vm : Machine) (a : Val) (m : Mem) : IO Mem :=
  match a with
  | .Vptr b _ => if LCC.Genv.block_is_volatile vm.genv b then vm.devices.get else return m
  | _ => return m

/-- The external functions with a meaning of their own, and the bit builtins,
    which CompCert defines by their expansion. -/
def known (ef : ExternalFunction) (args : Args) (m : Mem) : Option (Val × Mem) :=
  let world : World := ⟨fun _ _ _ => none, fun _ _ _ _ => none, fun _ _ _ _ _ => none, []⟩
  let value : Option (World × Trace × Val × Mem) → Option (Val × Mem) :=
    Option.map fun (_, _, v, m) => (v, m)
  match ef, args with
  | .EF_malloc, _ => value (Cexec.do_ef_malloc world args m)
  | .EF_free, _ => value (Cexec.do_ef_free world args m)
  | .EF_memcpy size al, _ => value (Cexec.do_ef_memcpy size al world args m)
  | .EF_debug .., _ | .EF_annot .., _ | .EF_builtin "__builtin_membar" _, _ => some (.Vundef, m)
  | .EF_annot_val .., [v] => some (v, m)
  | .EF_builtin name sg, _ | .EF_runtime name sg, _ =>
    match lookup_builtin_function name sg, args with
    | some f, _ => (builtin_function_sem f args).map (·, m)
    | none, [.Vint n] => (bits name 32 n.toNat).map (·, m)
    | none, [.Vlong n] => (bits name 64 n.toNat).map (·, m)
    | none, _ => none
  | _, _ => none
where
  bits (name : String) (width n : Nat) : Option Val :=
    if n = 0 then none
    else if name.startsWith "__builtin_clz" then some (.Vint (I32.repr (width - 1 - n.log2 : Nat)))
    else if name.startsWith "__builtin_ctz" then
      ((List.range width).find? n.testBit).map fun i => .Vint (I32.repr i)
    else none

def argument (abi : Archi.AbiKind) (rs : Regset) (m : Mem) (sg : Signature) : Option Args :=
  let one : Loc → Option Val
    | .R r => some (rs (preg_of r))
    | .S .Outgoing ofs ty => Mach.load_stack m (rs .SP) ty (POfs.repr (Stacklayout.fe_ofs_arg + 4 * ofs))
    | _ => none
  (loc_arguments abi sg).mapM fun
    | .One l => one l
    | .Twolong hi lo => return Val.longofwords (← one hi) (← one lo)

/-! ### printf

  The declared signature covers the format only. The other arguments are read
  as the ABI prescribes: in the registers that follow and then in slots of
  eight bytes on the stack for AAPCS64, always on the stack for Apple, where
  Conventions1.v stores whole slots (chunk Many64). -/

structure VaList where
  general : List Asm.Ireg
  floating : List Asm.Freg
  slot : Typ → MemoryChunk
  stack : Int := 0

def VaList.start : Archi.AbiKind → VaList
  | .AAPCS64 => ⟨[.X1, .X2, .X3, .X4, .X5, .X6, .X7], [.D0, .D1, .D2, .D3, .D4, .D5, .D6, .D7],
      chunk_of_type, 0⟩
  | .Apple => ⟨[], [], fun _ => .Many64, 0⟩

def VaList.next (rs : Regset) (m : Mem) (ty : Typ) (va : VaList) : Option (Val × VaList) :=
  match ty, va with
  | .Tfloat, { floating := r :: rest, .. } => some (rs (.FR r), { va with floating := rest })
  | .Tfloat, _ => slot
  | _, { general := r :: rest, .. } => some (rs (.IR r), { va with general := rest })
  | _, _ => slot
where slot := do
  let v ← Mem.loadv (va.slot ty) m (Val.offset_ptr (rs .SP) (POfs.repr va.stack))
  return (v, { va with stack := va.stack + 8 })

/-- `Interp.format_printf_value` prints an error text for an argument of the
    wrong kind, in particular for an undefined one. Here the run is stuck. -/
def formatValue (m : Mem) (spec : Interp.PrintfConversion) (v : Val) : Option String :=
  match spec.conversion, v with
  | 'p', .Vlong n => some (if n = 0 then "(nil)" else "0x" ++ String.ofList (Nat.toDigits 16 n.toNat))
  | 'p', .Vptr .. | _, .Vint _ | _, .Vlong _ | _, .Vfloat _ =>
    some (Interp.format_printf_value 0 m spec v)
  | _, _ => none

def pad (spec : Interp.PrintfConversion) (s : String) : String :=
  let blanks := String.ofList (List.replicate (spec.width.getD 0 - s.length) ' ')
  if spec.flags.contains '-' then s ++ blanks else blanks ++ s

partial def format (rs : Regset) (m : Mem) (va : VaList) : List Char → List Char → Option String
  | done, [] => some (String.ofList done.reverse)
  | done, '%' :: rest => do
    let (spec, rest) ← Interp.parse_printf_conversion rest
    let emit (s : String) (va : VaList) := format rs m va (s.toList.reverse ++ done) rest
    let wide := ["l", "ll", "z", "j", "t"].contains spec.length
    if spec.conversion = '%' then emit "%" va
    else if "aeEfgG".toList.contains spec.conversion then
      let (v, va) ← va.next rs m .Tfloat
      emit (← formatValue m spec v) va
    else if spec.conversion = 's' then
      let (.Vptr b ofs, va) ← va.next rs m .Tlong | none
      let limit := spec.precision.getD 1000000
      let rec chars : Nat → Int → List Char
        | 0, _ => []
        | n + 1, i => match Mem.load .Mint8unsigned m b i with
          | some (.Vint c) => if c = 0 then [] else Char.ofNat c.toNat :: chars n (i + 1)
          | _ => "<bad string>".toList
      emit (pad spec (String.ofList (chars limit (POfs.unsigned ofs)))) va
    else
      let (v, va) ← va.next rs m (if wide || spec.conversion = 'p' then .Tlong else .Tint)
      emit (← formatValue m { spec with length := if wide then "ll" else spec.length } v) va
  | done, c :: rest => format rs m va (c :: done) rest

def builtinArgument (ge : Genv) (rs : Regset) (m : Mem) : BuiltinArg Preg → Option Val
  | .BA x => some (rs x)
  | .BA_int n => some (.Vint n)
  | .BA_long n => some (.Vlong n)
  | .BA_float n => some (.Vfloat n)
  | .BA_single n => some (.Vsingle n)
  | .BA_loadstack chunk ofs => Mem.loadv chunk m (Val.offset_ptr (rs .SP) ofs)
  | .BA_addrstack ofs => some (Val.offset_ptr (rs .SP) ofs)
  | .BA_loadglobal chunk id ofs => Mem.loadv chunk m (LCC.Genv.symbol_address ge id ofs)
  | .BA_addrglobal id ofs => some (LCC.Genv.symbol_address ge id ofs)
  | .BA_splitlong hi lo => return Val.longofwords (← builtinArgument ge rs m hi) (← builtinArgument ge rs m lo)
  | .BA_addptr a b => return Val.addl (← builtinArgument ge rs m a) (← builtinArgument ge rs m b)

def steps : Nat := 4000000000

mutual
/-- Runs until control returns to the null address. -/
partial def loop (vm : Machine) (count : Nat) (s : State) : IO (Except Outcome State) := do
  let .State rs m := s
  if rs .PC = Vnullptr then return .ok s
  if count = steps then return .error (.stuck "too many steps")
  match advance vm.rel vm.genv s with
  | some s => loop vm (count + 1) (compact s)
  | none => match ← external vm rs m with
    | .ok s => loop vm (count + 1) (compact s)
    | .error e => return .error e

/-- The steps for builtins and external functions. -/
partial def external (vm : Machine) (rs : Regset) (m : Mem) : IO (Except Outcome State) := do
  let .Vptr b ofs := rs .PC | return .error (.stuck "the program counter is not a pointer")
  match LCC.Genv.find_funct_ptr vm.genv b with
  | some (.Internal f) =>
    match find_instr (POfs.unsigned ofs) f.fn_code with
    | some (.Pbuiltin ef args res) =>
      let some args := args.mapM (builtinArgument vm.genv rs m)
        | return .error (.stuck "argument of a builtin")
      match ← call vm ef args rs m with
      | .error e => return .error e
      | .ok (v, m) =>
        let rs := undef_regs (.IR .X16 :: .IR .X30 :: (destroyed_by_builtin ef).map preg_of) rs
        return .ok (.State (nextinstr (set_res res v rs)) m)
    | some _ => return .error (.stuck "instruction")
    | none => return .error (.stuck "no instruction")
  | some (.External ef) =>
    let some args := argument vm.kind rs m (ef_sig ef)
      | return .error (.stuck "argument of an external function")
    match ← call vm ef args rs m with
    | .error e => return .error e
    | .ok (v, m) =>
      let after := set_pair (loc_external_result (ef_sig ef)) v (undef_caller_save_regs rs)
      return .ok (.State (Asm.set after .PC (rs (.IR .X30))) m)
  | none => return .error (.stuck "no function")

partial def call (vm : Machine) (ef : ExternalFunction) (args : Args) (rs : Regset) (m : Mem) :
    IO (Except Outcome (Val × Mem)) := do
  if let some r := known ef args m then return .ok r
  match ef, args with
  | .EF_vload chunk, [a] =>
    let some v := Mem.loadv chunk (← accessed vm a m) a | return .error (.stuck "volatile load")
    return .ok (v, m)
  | .EF_vstore chunk, [.Vptr b ofs, v] =>
    let a := Val.Vptr b ofs
    let some m' := Mem.storev chunk (← accessed vm a m) a v
      | return .error (.stuck "volatile store")
    if LCC.Genv.block_is_volatile vm.genv b then
      vm.devices.set m'
      return .ok (.Vundef, m)
    else return .ok (.Vundef, m')
  | .EF_external "printf" _, [.Vptr b ofs] =>
    let some text := do format rs m (.start vm.kind) [] (← readString m b ofs).toList
      | return .error (.stuck "printf")
    writeBytes text
    return .ok (.Vint (I32.repr text.length), m)
  | .EF_external "write" _, [.Vint _, .Vptr b ofs, .Vlong n] =>
    let some bytes := Mem.loadbytes m b (POfs.unsigned ofs) n.toNat
      | return .error (.stuck "write: buffer")
    let some text := bytes.mapM fun | .Byte b => some (Char.ofNat b.toNat) | _ => none
      | return .error (.stuck "write: undefined bytes")
    writeBytes (String.ofList text)
    return .ok (.Vlong n, m)
  | .EF_external "strlen" _, [.Vptr b ofs] =>
    let some s := readString m b ofs | return .error (.stuck "strlen")
    return .ok (.Vlong (I64.repr s.length), m)
  | .EF_external "exit" _, [.Vint n] => return .error (.exit n.toNat.toUInt32)
  | .EF_external "sin" _, [.Vfloat x] => return .ok (float1 .sin x, m)
  | .EF_external "cos" _, [.Vfloat x] => return .ok (float1 .cos x, m)
  | .EF_external "qsort" _, [.Vptr b ofs, .Vlong n, .Vlong size, compare] =>
    sort vm b (POfs.unsigned ofs) n.toNat size.toNat compare rs m
  | .EF_external "bsearch" _, [key, .Vptr b ofs, .Vlong n, .Vlong size, compare] =>
    let mut m := m
    for i in [0:n.toNat] do
      let entry := Val.Vptr b (POfs.repr (POfs.unsigned ofs + i * size.toNat))
      match ← order vm compare key entry rs m with
      | .error e => return .error e
      | .ok (sign, m') =>
        m := m'
        if sign = 0 then return .ok (entry, m)
    return .ok (Vnullptr, m)
  | .EF_external name _, _ | .EF_builtin name _, _ | .EF_runtime name _, _ =>
    return .error (.stuck s!"unsupported external function {name}")
  | _, _ => return .error (.stuck "external call")

/-- Calls a comparison function of the program. -/
partial def order (vm : Machine) (compare x y : Val) (rs : Regset) (m : Mem) :
    IO (Except Outcome (Int × Mem)) := do
  let entry := set (set (set (set (undef_caller_save_regs rs) (.IR .X0) x) (.IR .X1) y)
    (.IR .X30) Vnullptr) .PC compare
  match ← loop vm 0 (.State entry m) with
  | .error e => return .error e
  | .ok (.State after m) =>
    let .Vint n := after (.IR .X0) | return .error (.stuck "result of a comparison function")
    return .ok (I32.signed n, m)

/-- Insertion sort with the comparison function of the program. -/
partial def sort (vm : Machine) (b : Block) (base : Int) (n size : Nat) (compare : Val)
    (rs : Regset) (m : Mem) : IO (Except Outcome (Val × Mem)) := do
  let address (i : Nat) := Val.Vptr b (POfs.repr (base + i * size))
  let mut m := m
  for i in [1:n] do
    let mut j := i
    while j > 0 do
      match ← order vm compare (address (j - 1)) (address j) rs m with
      | .error e => return .error e
      | .ok (sign, m') =>
        m := m'
        if sign ≤ 0 then break
        let some (x, y) := do
            let x ← Mem.loadbytes m b (base + (j - 1 : Nat) * size) size
            let y ← Mem.loadbytes m b (base + j * size) size
            return (x, y)
          | return .error (.stuck "qsort: elements")
        let some m' := do
            let m ← Mem.storebytes m b (base + (j - 1 : Nat) * size) y
            Mem.storebytes m b (base + j * size) x
          | return .error (.stuck "qsort: elements")
        m := m'
        j := j - 1
  return .ok (.Vundef, m)
end

def execute (kind : Archi.AbiKind) (p : Asm.Program) : IO Outcome := do
  let rel := Relocation.ofLow fun _ _ ofs => I64.zero_ext 12 ofs
  let plain : Asm.Program := { p with prog_defs := p.prog_defs.map fun
    | (id, .Gvar v) => (id, .Gvar { v with gvar_volatile := false, gvar_readonly := false })
    | d => d }
  let some devices := LCC.Genv.init_mem plain | return .stuck "initial memory"
  let vm : Machine := ⟨kind, LCC.Genv.globalenv p, rel, ← IO.mkRef devices⟩
  let some s := Asm.start p | return .stuck "initial memory"
  match ← loop vm 0 s with
  | .error e => return e
  | .ok s => match Asm.result s with
    | some n => return .exit (n.toNat.toUInt32 % 256)
    | none => return .stuck "result of main"

def option (flags : Clflags) : String → Option Clflags
  | "-fstruct-passing" => some { flags with option_fstruct_passing := true }
  | "-fpacked-structs" => some { flags with option_fpacked_structs := true }
  | "-funstructured-switch" => some { flags with option_funstructured_switch := true }
  | "-std=c11" => some flags
  | _ => none

/-- `ExpandedCompiler` on one unit: the builtins without an expansion proof,
    or the static bound of the stack. -/
def coverage (o : Pipeline.Options) (s : Pipeline.Source) : Except String String := do
  let asm ← Pipeline.compile o s
  let missing := asm.prog_defs.flatMap fun
    | (_, .Gfun (.Internal f)) => f.fn_code.filterMap fun
      | .Pbuiltin ef _ _ => if Expand.coveredExternal ef then none else some <| match ef with
        | .EF_builtin name _ => name
        | .EF_vload _ => "volatile load"
        | .EF_vstore _ => "volatile store"
        | .EF_memcpy .. => "memcpy"
        | _ => "other"
      | _ => none
    | _ => []
  if !missing.isEmpty then return s!"not covered: {", ".intercalate missing.eraseDups}"
  let _ ← Pipeline.withOracles o s ExpandedCompiler.compile
  let lowered ← Pipeline.withOracles o s Compiler.lower
  let .ok mach := Stacking.transf_program (abi := ⟨o.abi⟩) lowered | throw "Stacking"
  let need := ((PTree.get mach.prog_main (Expand.stackNeed o.abi mach)).getD 0 + 15) / 16 * 16 + Expanded.libraryStack
  match Pipeline.withOracles o s fun syms => ExpandedCompiler.transf_c_program syms need with
  | .ok _ => return s!"covered, {need} bytes of stack"
  | .error _ => return "covered, no static stack bound"

def usage := "usage: aarch64-run (linux|apple) [-coverage] [OPTION...] FILE.i"

def main (args : List String) : IO UInt32 := do
  let kind :: rest := args | throw (.userError usage)
  let abi ← match kind with
    | "linux" => pure Archi.AbiKind.AAPCS64
    | "apple" => pure Archi.AbiKind.Apple
    | _ => throw (.userError s!"unknown ABI {kind}")
  let (covered, rest) := match rest with
    | "-coverage" :: rest => (true, rest)
    | _ => (false, rest)
  let some flags := rest.dropLast.foldlM option Clflags.defaultFlags
    | throw (.userError "unknown option")
  let file := rest.getLastD ""
  let o : Pipeline.Options := { abi, flags }
  let text ← IO.FS.readFile file
  let rejected (e : String) : IO UInt32 := do
    IO.eprintln e
    return 125
  match Pipeline.parse o file text with
  | .error lines => rejected ("\n".intercalate lines)
  | .ok (source, _) =>
    if covered then match coverage o source with
      | .error e => rejected e
      | .ok result =>
        IO.println result
        return 0
    else match Pipeline.compile o source with
      | .error e => rejected e
      | .ok p => match ← execute abi p with
        | .exit n => return n
        | .stuck why =>
          IO.eprintln s!"stuck: {why}"
          return 123

end LCC.AArch64.RunC

def main := LCC.AArch64.RunC.main
