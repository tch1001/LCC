/-
  LCC — Lean C Compiler
  Cygwin Win64 scalar leaves. Home register arguments in the caller's four
  reserved slots. The remaining parameters already follow in positional
  eight-byte stack slots. Use scalar SSE2 returns, without x87 transfers.
-/
import LCC.X86.PlatformABI
import LCC.X86_32.Print
import LCC.Backend.PrintAsm

namespace LCC.X86_64.Win64
open X86_32 (Scalar State Code Stack)

/-- Insert a 32-bit padding word for the narrow scalar types. Duplicate
    the identifier so the first-match lookup cannot expose the padding. -/
def ids : List Ident → List Typ → List Ident
  | i :: xs, t :: ts =>
    if slot_typesize t = 1 then i :: i :: ids xs ts else i :: ids xs ts
  | _, _ => []

def types : List Typ → List Typ
  | t :: ts => if slot_typesize t = 1 then t :: .Tint :: types ts else t :: types ts
  | [] => []

/-- Each upper half of a narrow argument may contain arbitrary bits. -/
def padded : List Scalar → List Int32 → List Scalar
  | x :: xs, pads =>
    let ys := padded xs pads.tail
    if slot_typesize x.typ = 1 then x :: .int (pads.headD 0) :: ys else x :: ys
  | [], _ => []

def homeStack (args : List Scalar) (pads : List Int32) (ra : Int64) (tail : Stack) : Stack :=
  some (I64.loword ra) :: some (I64.hiword ra) ::
    ((X86_32.pack (padded args pads)).map some ++ tail)

/-- Use exactly the register locations assigned by loc_arguments_win64.
    The first home address is eight bytes above the saved return PC. -/
def homeMove (n : Nat) : Rpair Loc → Option Asm.Instruction
  | .One (.R r) =>
    let dst := X86_32.addr (2 + 2*n)
    match Asm.preg_of r with
    | .IR i => some (.Pmovq_mr dst i)
    | .FR f => some (.Pmovsd_mf dst f)
    | _ => none
  | _ => none

def home (sg : Signature) : Option Asm.code :=
  ((loc_arguments .cygwin sg).take 4).zipIdx.mapM (fun (l, n) => homeMove n l)

/-- In 64-bit mode, stack pointer arithmetic must act on all of RSP. -/
def widen : X86_32.Insn → Asm.Instruction
  | .sub8 => .Psubq_ri .RSP 8
  | .add8 => .Paddq_ri .RSP 8
  | i => i.asm

def finish : Typ → Asm.code
  | .Tlong => [.Psalq_ri .RDX 32, .Porq_rr .RAX .RDX, .Pret]
  | _ => [.Pret]

/-- The home stores, scalar body and ABI return are kept separately to
    expose the exact boundary of the scalar execution theorem. -/
structure Function where
  signature : Signature
  stores : Asm.code
  body : Code
  deriving Repr

def Function.asm (g : Function) : Asm.Function :=
  ⟨g.signature, g.stores ++ g.body.map widen ++ finish (proj_sig_res g.signature)⟩

def accepted (f : Cminor.Function) : Bool :=
  f.fn_sig.sig_cc == cc_default &&
  f.fn_sig.sig_args.all X86_32.scalarType && X86_32.scalarType f.fn_sig.sig_res &&
  f.fn_params.length == f.fn_sig.sig_args.length &&
  f.fn_vars.isEmpty && f.fn_stackspace == 0

def compile (f : Cminor.Function) : Option Function := do
  guard (accepted f)
  let .Sreturn (some e) := f.fn_body | none
  let prologue ← home f.fn_sig
  let ts := proj_sig_args f.fn_sig
  let (t, body) ← X86_32.lower (ids f.fn_params ts) (types ts) 2 e
  guard (t == proj_sig_res f.fn_sig && body.all X86_32.Insn.encodable)
  return ⟨f.fn_sig, prologue, body⟩

/-- Single-function COFF rendering via the platform printer. -/
def Function.text (g : Function) (name : String) : String :=
  let program : Asm.program :=
    { prog_defs := [(.xH, .Gfun (.Internal g.asm))]
      prog_public := [.xH]
      prog_main := .xH }
  PrintAsm.renderProgram
    { atomTable := fun _ => name, system := (target .cygwin).key.system, asm_supports_cfi := false }
    program

def emit (name : String) (f : Cminor.Function) : Option String := do
  guard (X86_32.validSymbol name)
  let g ← compile f
  return g.text name

theorem emit_spec {name txt : String} {f : Cminor.Function} (h : emit name f = some txt) :
    X86_32.validSymbol name = true ∧ ∃ g, compile f = some g ∧ txt = Function.text g name := by
  unfold emit guard at h
  split at h <;> try contradiction
  rename_i hn
  obtain ⟨g, hg, ht⟩ := Option.bind_eq_some_iff.mp
    (show (compile f).bind (fun g => some (g.text name)) = some txt from h)
  exact ⟨hn, g, hg, (Option.some.inj ht).symm⟩

end LCC.X86_64.Win64
