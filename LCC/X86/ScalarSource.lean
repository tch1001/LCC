/-
  LCC — Lean C Compiler
  Source adapter for the scalar x86 experiments. Keeps the regular driver
  closed. Reuses the verified Csyntax→Cminor prefix. The parser, preflight,
  elaborator and printer are outside the semantic claims in this module.
-/
import LCC.X86.ScalarLeaf
import LCC.X86.PlatformCompiler

namespace LCC.X86.ScalarSource

open Cparser

/-- The only long integer source type in the common subset is long long.
    Emitting an LP64 long as an IA32 long would silently change its ABI. -/
def scalarSpecs (specs : List spec_elem) : Bool :=
  let longs := specs.countP fun s => match s with
    | .SpecType .Tlong => true
    | _ => false
  !specs.isEmpty && (longs == 0 || longs == 2) && specs.all fun s =>
    match s with
    | .SpecType .Tint | .SpecType .Tsigned | .SpecType .Tunsigned
    | .SpecType .Tlong | .SpecType .Tfloat | .SpecType .Tdouble => true
    | _ => false

def scalarParams : List parameter → Bool
  | [.PARAM [.SpecType .Tvoid] none .JUSTBASE [] _] => true
  | ps => !ps.isEmpty && ps.all fun p => match p with
    | .PARAM ss (some _) .JUSTBASE [] _ => scalarSpecs ss
    | _ => false

/-- Decimal int/unsigned literals with identical C rank on ILP32 and LP64.
    Let the existing elaborator check the syntax of a floating literal. -/
def scalarConstant : constant → Bool
  | .CONST_INT s =>
    let u := s.endsWith "U" || s.endsWith "u"
    let digits := if u then (s.dropEnd 1).toString else s
    (digits == "0" || !digits.startsWith "0") &&
      match digits.toNat? with
      | some n => decide (n ≤ if u then 4294967295 else 2147483647)
      | none => false
  | .CONST_FLOAT f => match f.suffix_FI with
    | none | some "f" | some "F" => true
    | _ => false
  | _ => false

def scalarExpr : expression → Bool
  | .VARIABLE _ => true
  | .CONSTANT c => scalarConstant c
  | .UNARY .MINUS e | .UNARY .PLUS e | .UNARY .BNOT e => scalarExpr e
  | .CAST (ss, .JUSTBASE) (.SINGLE_INIT e) =>
    let narrow := ss.all fun s => match s with
      | .SpecType .Tchar | .SpecType .Tshort | .SpecType .Tint
      | .SpecType .Tsigned | .SpecType .Tunsigned => true
      | _ => false
    (scalarSpecs ss || (!ss.isEmpty && narrow)) && scalarExpr e
  | .BINARY op a b =>
    match op with
    | .ADD | .SUB | .MUL | .DIV | .BAND | .BOR | .XOR
    | .EQ | .NE | .LT | .LE | .GT | .GE => scalarExpr a && scalarExpr b
    | _ => false
  | _ => false

/-- Require public, prototyped pure leaves. In particular, a sizeof or
    pointer expression cannot be folded away before IA32 sees the source. -/
def scalarDefinition : definition → Bool
  | .FUNDEF specs (.Name name (.PROTO .JUSTBASE (ps, false)) [] _) []
      (.BLOCK [.RETURN (some e) _] _) _ =>
    X86_32.validSymbol name && scalarSpecs specs && scalarParams ps && scalarExpr e
  | _ => false

def toCminor (p : Csyntax.program) (atoms : Atoms.Table) : Res Cminor.program :=
  letI : CompilerOptions := Clflags.compilerOptions Clflags.defaultFlags
  letI : SimplExpr.FreshIdentOracle := Pipeline.freshIdentOracle atoms
  do
    let cl ← SimplExpr.transl_program p
    let sl ← SimplLocals.transf_program cl
    let sh ← Cshmgen.transl_program sl
    Cminorgen.transl_program sh

/-- This prefix has the original LCC memory model. Its theorem and the
    per-function scalar backend theorems have different endpoints. -/
theorem toCminor_correct [ExternalCalls] {p : Csyntax.program} {atoms : Atoms.Table}
    {cm : Cminor.program} (h : toCminor p atoms = .ok cm) :
    Smallstep.ForwardSimulation (Cstrategy.semantics p) (Cminor.semantics cm) := by
  letI : CompilerOptions := Clflags.compilerOptions Clflags.defaultFlags
  letI : SimplExpr.FreshIdentOracle := Pipeline.freshIdentOracle atoms
  unfold toCminor at h
  obtain ⟨cl, hcl, h⟩ := Res.bind_inversion h
  obtain ⟨sl, hsl, h⟩ := Res.bind_inversion h
  obtain ⟨sh, hsh, hcm⟩ := Res.bind_inversion h
  apply Smallstep.compose_forward_simulations
    (SimplExprproof.transl_program_correct p cl (SimplExprproof.transf_program_match hcl))
  apply Smallstep.compose_forward_simulations
    (SimplLocalsproof.transf_program_correct cl sl (SimplLocalsproof.match_transf_program hsl))
  apply Smallstep.compose_forward_simulations
    (Cshmgenproof.transl_program_correct sl sh (Cshmgenproof.transf_program_match hsh))
  exact Cminorgenproof.transl_program_correct sh cm (Cminorgenproof.transf_program_match hcm)

def emitFunction (t : Target) (name : String) (f : Cminor.Function) : Option String := do
  let e ← ScalarLeaf.resultExpr f.fn_body
  match t with
  | .x86_32 _ => X86_32.emit t name (ScalarLeaf.withReturn f e)
  | .x86_64 .cygwin => X86_64.Win64.emit name (ScalarLeaf.withReturn f e)
  | _ => none

theorem emit_ia32 {sys : X86_32.System} {name txt : String} {f : Cminor.Function}
    (h : emitFunction (.x86_32 sys) name f = some txt) :
    X86_32.validSymbol name = true ∧
    ∃ g, ScalarLeaf.ia32 f = some g ∧ txt = X86_32.Function.text g name := by
  obtain ⟨e, he, hg⟩ := Option.bind_eq_some_iff.mp h
  change X86_32.emit (.x86_32 sys) name (ScalarLeaf.withReturn f e) = some txt at hg
  obtain ⟨hn, _, _, g, hcomp, ht⟩ := X86_32.emit_spec hg
  exact ⟨hn, g, by simp [ScalarLeaf.ia32, he, hcomp], ht⟩

theorem emit_win64 {name txt : String} {f : Cminor.Function}
    (h : emitFunction (.x86_64 .cygwin) name f = some txt) :
    X86_32.validSymbol name = true ∧
    ∃ g, ScalarLeaf.win64 f = some g ∧ txt = X86_64.Win64.Function.text g name := by
  obtain ⟨e, he, hg⟩ := Option.bind_eq_some_iff.mp h
  change X86_64.Win64.emit name (ScalarLeaf.withReturn f e) = some txt at hg
  obtain ⟨hn, g, hcomp, ht⟩ := X86_64.Win64.emit_spec hg
  exact ⟨hn, g, by simp [ScalarLeaf.win64, he, hcomp], ht⟩

def emitDefs (t : Target) (atoms : Atoms.Table) :
    List (Ident × Globdef Cminor.fundef Unit) → Except String (List String)
  | [] => .ok []
  | (_, .Gfun (.External _)) :: ds => emitDefs t atoms ds
  | (id, .Gfun (.Internal f)) :: ds =>
    let name := Atoms.extern_atom atoms id
    match emitFunction t name f with
    | none => .error s!"{name}: unsupported signature, expression or stack offset"
    | some asm =>
      match emitDefs t atoms ds with
      | .error msg => .error msg
      | .ok tail => .ok (asm :: tail)
  | (_, .Gvar _) :: _ => .error "scalar unit contains a global variable"

/-- No unsupported internal function is silently discarded. -/
theorem emitDefs_coverage {t : Target} {atoms : Atoms.Table} {ds : List _}
    {pieces : List String} {id : Ident} {f : Cminor.Function}
    (h : emitDefs t atoms ds = .ok pieces)
    (hm : (id, .Gfun (.Internal f)) ∈ ds) :
    ∃ txt, txt ∈ pieces ∧ emitFunction t (Atoms.extern_atom atoms id) f = some txt := by
  induction ds generalizing pieces with
  | nil => cases hm
  | cons d ds ih =>
    rcases d with ⟨i, d⟩
    cases d with
    | Gvar v => contradiction
    | Gfun g =>
      cases g with
      | External ef =>
        simp only [List.mem_cons, Prod.mk.injEq, Globdef.Gfun.injEq] at hm
        exact ih h (hm.resolve_left (by intro h; cases h.2))
      | Internal g =>
        simp only [emitDefs] at h
        split at h <;> try contradiction
        rename_i txt ht
        split at h <;> try contradiction
        rename_i tail htail
        obtain rfl := Except.ok.inj h
        rcases List.mem_cons.mp hm with hmem | hmem
        · cases hmem
          exact ⟨txt, List.mem_cons_self, ht⟩
        · obtain ⟨a, ha, he⟩ := ih htail hmem
          exact ⟨a, List.mem_cons_of_mem _ ha, he⟩

def emitScalarProgram (t : Target) (atoms : Atoms.Table) (cm : Cminor.program) :
    Except String String := do
  let pieces ← emitDefs t atoms cm.prog_defs
  if pieces.isEmpty then throw "no scalar definitions"
  return String.join pieces

/-- Pure source entry point for preprocessed C. The LP64 front end is used
    only after a Cabs-level check excluding layout-sensitive syntax. -/
def frontend (filename text : String) : Except String Driver.FrontendHook.Translation := do
  let checked ← Parse.check_preprocessed filename text
  let defs ← Parse.parse_string filename checked
  unless !defs.isEmpty && defs.all scalarDefinition do
    throw "expected public scalar functions each containing a single return expression"
  let tr := Driver.FrontendHook.run {} filename checked
  let .ok (u, _) := tr | throw (String.join (Driver.FrontendHook.diagnosticLines tr))
  return u

def compile (t : Target) (filename text : String) : Except String String := do
  match t with
  | .x86_32 _ | .x86_64 _ => pure ()
  | _ => throw "not an x86 target"
  let u ← frontend filename text
  let (p, atoms, decl) := u.toCallbackOutput
  match t with
  | .x86_32 _ | .x86_64 .cygwin =>
    match toCminor p atoms with
    | .error msg => throw (Pipeline.errmsgToString atoms msg)
    | .ok cm => emitScalarProgram t atoms cm
  | .x86_64 sys => return (← X86_64.compileCsyntax sys p atoms decl).text
  | _ => throw "not an x86 target"

end LCC.X86.ScalarSource
