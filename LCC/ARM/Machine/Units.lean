/- Executables from several C files. Each file is compiled by itself, the
   results are linked, and the stack that the linked program needs is checked.
   The theorem is about the C program that the files link to.

   Linking of CompCert C programs is by identifiers, so the front end, which is
   not verified, must give a name the same identifier in every file. -/
import LCC.ARM.Machine.Executable

namespace LCC.ARM.Pipeline

open LCC.Smallstep
open Upper (Conf)
open Upper.Bridge (Agree)

/-- The files of a program. The other fields are for all files together. -/
structure Units (cfg : Config) where
  programs : NList (@ExpandedC.Program ⟨cfg⟩)
  atoms : Atoms.Table
  decls : LCC.C2C.AtomTable
  reserved : List Mreg

namespace Units

/-! ## Front end -/

/-- The names of the functions and variables that a file keeps to itself. -/
def privates {cfg : Config} (s : Source cfg) : List String :=
  letI : Conf := ⟨cfg⟩
  s.program.prog_defs.filterMap fun (id, g) =>
    let defined := match g with
      | .Gfun (.Internal _) => true
      | .Gfun (.External ..) => false
      | .Gvar v => !v.gvar_init.isEmpty
    if defined && !s.program.prog_public.contains id then some (Atoms.extern_atom s.atoms id) else none

/-- Names stand for what they stand for in `old`, or for nothing yet. -/
def forget (old : Atoms.Table) (names : List String) (atoms : Atoms.Table) : Atoms.Table :=
  { atoms with atom_of_string := names.foldl (init := atoms.atom_of_string) fun t n =>
      match old.atom_of_string[n]? with
      | some a => t.insert n a
      | none => t.erase n }

/-- `FrontendHook.translate` with the names of the files before. -/
def translate [Conf] (flags : Clflags) (atoms : Atoms.Table) (name text : String) :
    LCC.Cparser.Diagnostics.Diag Upper.FrontendHook.Translation := do
  LCC.Cparser.Diagnostics.reset
  let text ← match LCC.Cparser.Parse.check_preprocessed name text with
    | .ok checked => pure checked
    | .error message => LCC.Cparser.Diagnostics.fatal_error_raw (message ++ "\n")
  let ast ← match LCC.Cparser.Parse.parse_string name text with
    | .ok ast => pure ast
    | .error message => LCC.Cparser.Diagnostics.fatal_error_raw (message ++ "\n")
  let (initial, gensym) := Upper.FrontendHook.initialEnvironment
  let (cAst, elabState) ← StateT.run (Upper.Cparser.Elab.elab_file ast) { initial, gensym }
  LCC.Cparser.Diagnostics.check_errors
  let transformed ← Upper.FrontendHook.transformWithDebug flags initial elabState cAst
  LCC.Cparser.Diagnostics.check_errors
  let (csyntax, c2cState) ← StateT.run
    (Upper.Cfrontend.C2C.convertProgramWithDebugEvents initial Upper.Cfrontend.C2C.process_pragma transformed.unblockEvents transformed.program)
    { flags, atoms, attributeRegistry := elabState.attributeRegistry }
  pure { cAst := transformed.program, csyntax, elabState, unblockEvents := transformed.unblockEvents, c2cState }

mutual
/-- The names in an expression. -/
def mentions (t : PTree.t Unit) : Upper.Csyntax.expr → PTree.t Unit
  | .Eval .. | .Esizeof .. | .Ealignof .. | .Eloc .. => t
  | .Evar x _ => PTree.set x () t
  | .Efield e _ _ | .Evalof e _ | .Ederef e _ | .Eaddrof e _ | .Eunop _ e _ | .Ecast e _ | .Epostincr _ e _ | .Eparen e _ _ => mentions t e
  | .Ebinop _ a b _ | .Eseqand a b _ | .Eseqor a b _ | .Eassign a b _ | .Eassignop _ a b _ _ | .Ecomma a b _ => mentions (mentions t a) b
  | .Econdition a b c _ => mentions (mentions (mentions t a) b) c
  | .Ecall f l _ => mentionsAll (mentions t f) l
  | .Ebuiltin _ _ l _ => mentionsAll t l
def mentionsAll (t : PTree.t Unit) : Upper.Csyntax.exprlist → PTree.t Unit
  | .Enil => t
  | .Econs e l => mentionsAll (mentions t e) l
end

mutual
/-- The names in a statement. -/
def mentioned (t : PTree.t Unit) : Upper.Csyntax.statement → PTree.t Unit
  | .Sskip | .Sbreak | .Scontinue | .Sreturn none | .Sgoto _ => t
  | .Sdo e | .Sreturn (some e) => mentions t e
  | .Ssequence a b => mentioned (mentioned t a) b
  | .Sifthenelse e a b => mentioned (mentioned (mentions t e) a) b
  | .Swhile e a | .Sdowhile e a => mentioned (mentions t e) a
  | .Sfor a e b c => mentioned (mentioned (mentioned (mentions t e) a) b) c
  | .Sswitch e l => mentionedCases (mentions t e) l
  | .Slabel _ a => mentioned t a
def mentionedCases (t : PTree.t Unit) : Upper.Csyntax.labeled_statements → PTree.t Unit
  | .LSnil => t
  | .LScons _ a l => mentionedCases (mentioned t a) l
end

/-- Drop the functions that a file declares and does not mention. The front
    end declares all builtins in each file. What remains are the declared
    functions of `Stubs.lean`, to which the compiler makes calls. -/
def prune {cfg : Config} (p : @ExpandedC.Program ⟨cfg⟩) : @ExpandedC.Program ⟨cfg⟩ :=
  letI : Conf := ⟨cfg⟩
  let names := p.prog_defs.foldl (init := PTree.empty Unit) fun t (_, g) => match g with
    | .Gfun (.Internal f) => mentioned t f.fn_body
    | .Gfun (.External ..) => t
    | .Gvar v => v.gvar_init.foldl (init := t) fun t d => match d with
      | .Init_addrof x _ => PTree.set x () t
      | _ => t
  let unused := p.prog_defs.filterMap fun (id, g) => match g with
    | .Gfun (.External ef ..) => if (PTree.get id names).isSome || (A32.stub cfg.soft ef).isSome then none else some id
    | _ => none
  { p with prog_defs := p.prog_defs.filter fun (id, _) => !unused.contains id
           prog_public := p.prog_public.filter fun id => !unused.contains id }

/-- Parse one more file. -/
def parse (o : Options) (atoms : Atoms.Table) (name text : String) : Except (List String) (Source o.cfg × List String) :=
  letI : Conf := ⟨o.cfg⟩
  let r : Upper.FrontendHook.RunResult :=
    LCC.Cparser.Diagnostics.Diag.run (translate { o.flags with option_g := false } atoms name text) { o.diagnostics with messages := #[] }
  match r with
  | .ok (t, _) =>
    .ok (⟨prune t.csyntax, t.c2cState.atoms, t.c2cState.decl_atom, t.c2cState.pragmaMetadata.reserved_registers⟩, Upper.FrontendHook.diagnosticLines r)
  | .error _ => .error (Upper.FrontendHook.diagnosticLines r)

/-- The first file is `s`. -/
def add {cfg : Config} (s : Source cfg) : List (Source cfg) → Units cfg
  | [] => ⟨.nbase s.program, s.atoms, s.decls, s.reserved⟩
  | s' :: l =>
    let u := add s' l
    ⟨.ncons s.program u.programs, u.atoms, (PTree.elements s.decls).foldl (fun t (id, i) => if (PTree.get id t).isSome then t else PTree.set id i t) u.decls,
      s.reserved ++ u.reserved⟩

/-- Parse the files of a program, with the warnings. A private name must not
    have the identifier that the name has in another file, so a file that uses
    a name from before for something private is parsed again. -/
def parseAll (o : Options) (atoms : Atoms.Table) : List (String × String) → Except (List String) (List (Source o.cfg) × List String)
  | [] => .ok ([], [])
  | (name, text) :: l => do
    let (s, warnings) ← parse o atoms name text
    let clash := (privates s).filter atoms.atom_of_string.contains
    let (s, warnings) ← if clash.isEmpty then pure (s, warnings) else parse o (forget {} clash atoms) name text
    let (ss, more) ← parseAll o (forget atoms (privates s) s.atoms) l
    return (s :: ss, warnings ++ more)

/-! ## Compilation -/

/-- A stage of the verified compiler for several files, with the oracles. -/
def oracles {α : Sort u} (o : Options) (s : Units o.cfg)
    (stage : [Conf] → [CompilerOptions] → [Upper.SimplExpr.FreshIdentOracle] →
      [Upper.Selection.IfConversionHeuristic] → [Upper.RTLgen.BranchPredictionOracle] →
      [Upper.Inlining.InliningOracle] → [Upper.Allocation.RegallocOracle] → Linearize.Oracle →
      NList ExpandedC.Program → α) : α :=
  letI : Conf := ⟨o.cfg⟩
  letI : CompilerOptions := { Clflags.compilerOptions o.flags with thumb := o.cfg.thumb }
  letI : Upper.SimplExpr.FreshIdentOracle := ⟨fun _ => Atoms.first_unused_ident s.atoms⟩
  letI : Upper.Selection.IfConversionHeuristic := Upper.Selectionaux.mkIfConversionHeuristic
    { option_fifconversion := o.flags.option_fifconversion
      option_Obranchless := o.flags.option_Obranchless }
  letI : Upper.Inlining.InliningOracle :=
    Upper.Inliningaux.mkInliningOracle { flags := o.flags, atoms := s.decls }
  letI : Upper.Allocation.RegallocOracle :=
    ⟨Upper.Regalloc.regalloc_with_config { reserved_registers := s.reserved }⟩
  stage Linearizeaux.enumerate_aux s.programs

/-- Compile the files and link them. `size` bytes of stack are enough for the
    program. -/
def build (o : Options) (size : Int) (s : Units o.cfg) : Except String Asm.Program :=
  match oracles o s fun oracle => ExpandedC.buildUnits oracle size with
  | .ok p => .ok p
  | .error m => .error (message s.atoms m)

/-- The C program that the files are. -/
def linked {cfg : Config} (s : Units cfg) : Option (@ExpandedC.Program ⟨cfg⟩) :=
  letI : Conf := ⟨cfg⟩
  Upper.link_list s.programs

/-- The ELF file of the program. -/
def executable (o : Options) (size : Nat) (s : Units o.cfg) : Except String ByteArray :=
  if o.cfg.thumb then .error "executables are for ARM state, not Thumb"
  else if s.linked.isNone then .error "the files do not link"
  else (s.build o size).bind fun p => (@place A32.Elf.caller o.cfg A32.Elf.codeStart size p).bind fun r =>
    match A32.Elf.write r with
    | some f => .ok f
    | none => .error "the executable file is not as expected"

/-! ## Correctness -/

variable {o : Options} {s : Units o.cfg} {size : Nat} {f : ByteArray} {start : A32.MState}

/-- What holds for all oracles holds for those of the driver. -/
theorem oracles_all {stage : [Conf] → [CompilerOptions] → [Upper.SimplExpr.FreshIdentOracle] →
      [Upper.Selection.IfConversionHeuristic] → [Upper.RTLgen.BranchPredictionOracle] →
      [Upper.Inlining.InliningOracle] → [Upper.Allocation.RegallocOracle] → Linearize.Oracle →
      NList ExpandedC.Program → Prop}
    (h : ∀ [Conf] [CompilerOptions] [Upper.SimplExpr.FreshIdentOracle] [Upper.Selection.IfConversionHeuristic]
      [Upper.RTLgen.BranchPredictionOracle] [Upper.Inlining.InliningOracle] [Upper.Allocation.RegallocOracle]
      (oracle : Linearize.Oracle) (p : NList ExpandedC.Program), stage oracle p) : oracles o s stage := by
  have h : ∀ (a : Conf) (b : CompilerOptions) (c : Upper.SimplExpr.FreshIdentOracle)
      (d : Upper.Selection.IfConversionHeuristic) (e : Upper.RTLgen.BranchPredictionOracle)
      (f : Upper.Inlining.InliningOracle) (g : Upper.Allocation.RegallocOracle) (l : Linearize.Oracle)
      (p : NList (@ExpandedC.Program a)), @stage a b c d e f g l p := fun a b c d e f g => @h a b c d e f g
  exact h _ _ _ _ _ _ _ _ _

theorem executable_ok (h : executable o size s = .ok f) :
    ∃ c p r, s.linked = some c ∧ (oracles o s fun oracle => ExpandedC.buildUnits oracle size) = .ok p ∧
      @place A32.Elf.caller o.cfg A32.Elf.codeStart size p = .ok r ∧ A32.Elf.write r = some f := by
  unfold executable at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i some_
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (fun e : s.linked = none => some_ (by rw [e]; rfl))
  cases hp : s.build o size with
  | error => rw [hp] at h; cases h
  | ok p =>
    rw [hp] at h
    change (@place A32.Elf.caller o.cfg A32.Elf.codeStart size p).bind _ = _ at h
    cases hr : @place A32.Elf.caller o.cfg A32.Elf.codeStart size p with
    | error => rw [hr] at h; cases h
    | ok r =>
      rw [hr] at h
      change (match A32.Elf.write r with | some f => _ | none => _) = _ at h
      split at h <;> cases h
      refine ⟨c,p,r,hc,?_,hr,by assumption⟩
      unfold build at hp
      split at hp <;> cases hp
      assumption

/-- Every behaviour of a process that runs the executable is one that C allows
    for the linked program, with the low byte of the result as its exit
    status, or continues one in which that program goes wrong. -/
theorem executable_correct (h : executable o size s = .ok f) (started : A32.Elf.Started f size start) :
    letI : Conf := ⟨o.cfg⟩
    letI := Upper.syscalls
    ∃ c, s.linked = some c ∧ BackwardSimulation (A32.status (ExpandedC.semantics c))
      (A32.process o.cfg.target (A32.Elf.zones f size (start.x 13)) (ExpandedC.semantics c).symbolenv start) := by
  letI : Conf := ⟨o.cfg⟩
  letI := Upper.syscalls
  obtain ⟨c,p,r,hc,hp,hr,hf⟩ := executable_ok h
  obtain ⟨first,wrapped,launch⟩ := A32.Elf.started_launch (t := o.cfg.target) hf started
  letI := A32.Elf.caller
  have := oracles_all (o := o) (s := s) (stage := fun oracle ps => ∀ c, A32.Plain Conf.cfg → Agree Events.syscalls →
      A32.Surroundings Events.syscalls size p (A32.Elf.zones f size (start.x 13)) r.address (library o.cfg (A32.Elf.zones f size (start.x 13)) r) first →
      Upper.link_list ps = some c → ExpandedC.buildUnits oracle size ps = .ok p →
      BackwardSimulation (ExpandedC.semantics c)
        (A32.running (library o.cfg (A32.Elf.zones f size (start.x 13)) r) (A32.Elf.zones f size (start.x 13)) first p))
    fun _ _ c plain A around linked h => A32.buildUnits_backward plain A Events.syscalls_ok h linked around
  exact ⟨c,hc,A32.process_backward (place_alone hr launch (this c (place_ok hr).1 (@Upper.syscalls_agree ⟨o.cfg⟩)
    (place_surroundings hr launch _) hc hp)) (fun _ => rfl) wrapped⟩

/-- If the linked program `c` never goes wrong, in no evaluation order, its own
    behaviours are the only ones of the process. -/
theorem executable_safe {c : @ExpandedC.Program ⟨o.cfg⟩} (h : executable o size s = .ok f) (started : A32.Elf.Started f size start)
    (linked : s.linked = some c) {b : ProgramBehavior}
    (safe : letI : Conf := ⟨o.cfg⟩; letI := Upper.syscalls; ∀ b, ProgramBehaves (A32.status (ExpandedC.semantics c)) b → not_wrong b)
    (run : letI : Conf := ⟨o.cfg⟩; letI := Upper.syscalls
      ProgramBehaves (A32.process o.cfg.target (A32.Elf.zones f size (start.x 13)) (ExpandedC.semantics c).symbolenv start) b) :
    letI : Conf := ⟨o.cfg⟩
    letI := Upper.syscalls
    ProgramBehaves (A32.status (ExpandedC.semantics c)) b := by
  letI : Conf := ⟨o.cfg⟩
  letI := Upper.syscalls
  obtain ⟨c',hc,sim⟩ := executable_correct h started
  cases linked.symm.trans hc
  exact backward_simulation_same_safe_behavior sim safe run

end Units

end LCC.ARM.Pipeline
