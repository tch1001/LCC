/-
  From C text to the printed assembly without running the program.

  `compileWideExpanded` runs the program to validate the expansion.
  `compileStatic` asks for a static check of the Asm instead, which bounds
  the stack, and the expansion is proved for every accepted program. The
  external functions are not an input of the compiler. The theorem holds
  for every library.

  Recursive programs have no static bound. `compileCode` accepts them, and
  its theorem has a second case: the execution runs out of stack.

  The compiler copies a small structure with loads and stores of up to 8
  bytes. Such bytes need not be a value, and `Raw.semantics` moves them in
  one step. `compileStaticRaw` and `compileCodeRaw` also return the program
  before the expansion, which determines the positions of these copies. `compileStatic` and `compileCode` accept
  the units without such copies, for which `Open.semantics` is enough.
-/
import LCC.Driver.ExpandedCompiler
import LCC.Driver.Integration.ObjectWide

namespace LCC.Integration

open Cparser Cfrontend Driver.FrontendHook Diagnostics
open Cparser.CSemantics (Objects.Behaves)
open C2CProof.Objects (Honest Plain baseAtom)
open AsmexpandProof (Raw.semantics Raw.Overflows Heap.semantics Heap.Overflows Write.semantics Write.Overflows Open.change)
open AsmexpandProof.Static (marks wholeValues marks_nowhere Mode Mode.semantics Mode.semantics_raw Mode.semantics_heap
  Mode.semantics_write Mode.Overflows Mode.overflows_raw Mode.overflows_heap Mode.overflows_write Restricts Allowed
  restricts_guarded restricts_guardedWriter allowed_meaning allowed_change)

variable {opts : Pipeline.Options} {name text : String} {c : Capture}

/-- The compiler's result comes from its verified passes. -/
theorem traceResult_chain {tr : Translation} {p : Asm.program} (h : traceResult opts tr = .ok p) :
    letI : CompilerOptions := Clflags.compilerOptions opts.flags
    letI : SelectOp.SymbolRelocationOracle := ⟨Pipeline.symbolIsRelocatable opts tr.c2cState.decl_atom⟩
    letI : Selection.IfConversionHeuristic := Backend.Selectionaux.mkIfConversionHeuristic
      { option_fifconversion := opts.flags.option_fifconversion
        option_Obranchless := opts.flags.option_Obranchless }
    letI : Inlining.InliningOracle :=
      Inliningaux.mkInliningOracle { flags := opts.flags, atoms := tr.c2cState.decl_atom }
    letI : Allocation.RegallocOracle := ⟨Regalloc.regalloc_with_config (allocator tr)⟩
    Compiler.match_prog tr.csyntax p := by
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  letI : SimplExpr.FreshIdentOracle := Pipeline.freshIdentOracle tr.c2cState.atoms
  letI : SelectOp.SymbolRelocationOracle := ⟨Pipeline.symbolIsRelocatable opts tr.c2cState.decl_atom⟩
  letI : Selection.IfConversionHeuristic := Backend.Selectionaux.mkIfConversionHeuristic
    { option_fifconversion := opts.flags.option_fifconversion
      option_Obranchless := opts.flags.option_Obranchless }
  letI : Inlining.InliningOracle :=
    Inliningaux.mkInliningOracle { flags := opts.flags, atoms := tr.c2cState.decl_atom }
  letI : Allocation.RegallocOracle := ⟨Regalloc.regalloc_with_config (allocator tr)⟩
  exact Compiler.transf_c_program_match ((CompilerTrace.transf_c_program_outcome tr.csyntax).symm.trans h)

section
variable {L : CSemantics.Objects.Library} {W : CSemantics.Objects.Writer} {tr : Translation} {p q : Asm.program}
  (quiet : opts.flags.option_g = false) (compiled : traceResult opts tr = .ok p)
include quiet compiled

/-- The expanded program behaves like the source, in each of its semantics:
    without `malloc`, with it, and with external functions that write memory. -/
theorem mode_expanded_behaviors [Mode] {C C' : ExternalCalls} {F : AsmexpandProof.Open.Meaning} (less : Restricts C C')
    (allowed : @Allowed _ C' F) (target : Smallstep.Determinate (Mode.semantics F (marks p) q))
    (check : AsmexpandProof.Static.staticCheck p Mode.heap = true) (exp : expand opts tr p = .ok q) {t : Trace} {r : Int32}
    (csem : ∀ b, ProgramBehaves (@Csem.semantics C tr.csyntax) b ↔ b = .Terminates t r) :
    ∀ b, ProgramBehaves (Mode.semantics F (marks p) q) b ↔ b = .Terminates t r := by
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  letI : SelectOp.SymbolRelocationOracle := ⟨Pipeline.symbolIsRelocatable opts tr.c2cState.decl_atom⟩
  letI : Selection.IfConversionHeuristic := Backend.Selectionaux.mkIfConversionHeuristic
    { option_fifconversion := opts.flags.option_fifconversion
      option_Obranchless := opts.flags.option_Obranchless }
  letI : Inlining.InliningOracle :=
    Inliningaux.mkInliningOracle { flags := opts.flags, atoms := tr.c2cState.decl_atom }
  letI : Allocation.RegallocOracle := ⟨Regalloc.regalloc_with_config (allocator tr)⟩
  letI : Asmexpandaux.InternStringOracle := Atoms.Table.toOracle tr.c2cState.atoms
  have back := ExpandedCompiler.mode_backward less allowed target (show debug () = false from quiet) (traceResult_chain compiled) check exp
  have only : ∀ b, ProgramBehaves (Mode.semantics F (marks p) q) b →
      b = .Terminates t r := fun b hb =>
    (csem b).mp (backward_simulation_same_safe_behavior back (fun b hb => by rw [(csem b).mp hb]; trivial) hb)
  obtain ⟨b, hb⟩ := program_behaves_exists (Mode.semantics F (marks p) q)
  exact fun b' => ⟨only b', fun eq => by rw [eq, ← only b hb]; exact hb⟩

theorem mode_expanded_or_overflows [Mode] {C C' : ExternalCalls} {F : AsmexpandProof.Open.Meaning} (less : Restricts C C')
    (allowed : @Allowed _ C' F)
    (check : AsmexpandProof.Static.codeCheck p Mode.heap = true) (exp : expand opts tr p = .ok q) {t : Trace} {r : Int32}
    (csem : ∀ b, ProgramBehaves (@Csem.semantics C tr.csyntax) b ↔ b = .Terminates t r) :
    (∀ b, ProgramBehaves (Mode.semantics F (marks p) q) b ↔ b = .Terminates t r) ∨
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Mode.Overflows F (marks p) q t₁ := by
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  letI : SelectOp.SymbolRelocationOracle := ⟨Pipeline.symbolIsRelocatable opts tr.c2cState.decl_atom⟩
  letI : Selection.IfConversionHeuristic := Backend.Selectionaux.mkIfConversionHeuristic
    { option_fifconversion := opts.flags.option_fifconversion
      option_Obranchless := opts.flags.option_Obranchless }
  letI : Inlining.InliningOracle :=
    Inliningaux.mkInliningOracle { flags := opts.flags, atoms := tr.c2cState.decl_atom }
  letI : Allocation.RegallocOracle := ⟨Regalloc.regalloc_with_config (allocator tr)⟩
  letI : Asmexpandaux.InternStringOracle := Atoms.Table.toOracle tr.c2cState.atoms
  exact ExpandedCompiler.mode_terminates_or_overflows less allowed (show debug () = false from quiet)
    (traceResult_chain compiled) check exp fun b hb => (csem b).mp hb

/-- **The expanded program behaves like the source**, for a Csyntax program
    with one behaviour. -/
theorem expanded_behaviors
    (check : AsmexpandProof.Static.staticCheck p = true) (exp : expand opts tr p = .ok q) {t : Trace} {r : Int32}
    (csem : ∀ b, ProgramBehaves (@Csem.semantics L.calls tr.csyntax) b ↔ b = .Terminates t r) :
    ∀ b, ProgramBehaves (Raw.semantics (AsmexpandProof.Open.meaning L) (marks p) q) b ↔ b = .Terminates t r :=
  letI : Mode := { heap := false }
  Mode.semantics_raw rfl rfl _ _ q ▸ mode_expanded_behaviors quiet compiled (restricts_guarded L) (allowed_meaning rfl L)
    (Mode.semantics_raw rfl rfl _ _ q ▸ ExpandedCompiler.raw_determinate L _ q) check exp csem

/-- **Without a bound on the stack:** the expanded program behaves like the
    source, or it runs out of stack after a part of the events. -/
theorem expanded_or_overflows
    (check : AsmexpandProof.Static.codeCheck p = true) (exp : expand opts tr p = .ok q) {t : Trace} {r : Int32}
    (csem : ∀ b, ProgramBehaves (@Csem.semantics L.calls tr.csyntax) b ↔ b = .Terminates t r) :
    (∀ b, ProgramBehaves (Raw.semantics (AsmexpandProof.Open.meaning L) (marks p) q) b ↔ b = .Terminates t r) ∨
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Raw.Overflows (AsmexpandProof.Open.meaning L) (marks p) q t₁ :=
  letI : Mode := { heap := false }
  Mode.overflows_raw rfl rfl _ _ q ▸ Mode.semantics_raw rfl rfl _ _ q ▸
    mode_expanded_or_overflows quiet compiled (restricts_guarded L) (allowed_meaning rfl L) check exp csem

/-- The same for programs with `malloc` and `free`. -/
theorem heap_expanded_behaviors
    (check : AsmexpandProof.Static.staticCheck p true = true) (exp : expand opts tr p = .ok q) {t : Trace} {r : Int32}
    (csem : ∀ b, ProgramBehaves (@Csem.semantics L.calls tr.csyntax) b ↔ b = .Terminates t r) :
    ∀ b, ProgramBehaves (Heap.semantics (AsmexpandProof.Open.meaning L) (marks p) q) b ↔ b = .Terminates t r :=
  letI : Mode := { heap := true }
  Mode.semantics_heap rfl rfl _ _ q ▸ mode_expanded_behaviors quiet compiled (restricts_guarded L) (allowed_meaning rfl L)
    (Mode.semantics_heap rfl rfl _ _ q ▸ ExpandedCompiler.heap_determinate L _ q) check exp csem

theorem heap_expanded_or_overflows
    (check : AsmexpandProof.Static.codeCheck p true = true) (exp : expand opts tr p = .ok q) {t : Trace} {r : Int32}
    (csem : ∀ b, ProgramBehaves (@Csem.semantics L.calls tr.csyntax) b ↔ b = .Terminates t r) :
    (∀ b, ProgramBehaves (Heap.semantics (AsmexpandProof.Open.meaning L) (marks p) q) b ↔ b = .Terminates t r) ∨
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Heap.Overflows (AsmexpandProof.Open.meaning L) (marks p) q t₁ :=
  letI : Mode := { heap := true }
  Mode.overflows_heap rfl rfl _ _ q ▸ Mode.semantics_heap rfl rfl _ _ q ▸
    mode_expanded_or_overflows quiet compiled (restricts_guarded L) (allowed_meaning rfl L) check exp csem

/-- The same for external functions that write memory, and `malloc` and `free`. -/
theorem write_expanded_behaviors
    (check : AsmexpandProof.Static.staticCheck p true = true) (exp : expand opts tr p = .ok q) {t : Trace} {r : Int32}
    (csem : ∀ b, ProgramBehaves (@Csem.semantics W.calls tr.csyntax) b ↔ b = .Terminates t r) :
    ∀ b, ProgramBehaves (Write.semantics (Open.change W) (marks p) q) b ↔ b = .Terminates t r :=
  letI : Mode := { heap := true, writes := some (Open.change W) }
  Mode.semantics_write rfl AsmexpandProof.Open.silent _ q ▸
    mode_expanded_behaviors quiet compiled (restricts_guardedWriter W) (allowed_change rfl _)
      (Mode.semantics_write rfl AsmexpandProof.Open.silent _ q ▸ ExpandedCompiler.write_determinate W _ q) check exp csem

theorem write_expanded_or_overflows
    (check : AsmexpandProof.Static.codeCheck p true = true) (exp : expand opts tr p = .ok q) {t : Trace} {r : Int32}
    (csem : ∀ b, ProgramBehaves (@Csem.semantics W.calls tr.csyntax) b ↔ b = .Terminates t r) :
    (∀ b, ProgramBehaves (Write.semantics (Open.change W) (marks p) q) b ↔ b = .Terminates t r) ∨
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Write.Overflows (Open.change W) (marks p) q t₁ :=
  letI : Mode := { heap := true, writes := some (Open.change W) }
  Mode.overflows_write rfl AsmexpandProof.Open.silent _ q ▸ Mode.semantics_write rfl AsmexpandProof.Open.silent _ q ▸
    mode_expanded_or_overflows quiet compiled (restricts_guardedWriter W) (allowed_change rfl _) check exp csem

end

/-- The programs of `compileWide` after the expansion, if the code passes
    a check. The first one is the program before the expansion, whose
    `marks` are the positions of small copies in the others. The last one is
    what the driver prints. With `temps`, functions of the unit can return
    structures, and `late` is for `compileWide`. -/
def compileMarked (check : Asm.program → Bool) (opts : Pipeline.Options) (name : String) (c : Capture)
    (temps : Bool := false) (late : Bool := true) : Option (Asm.program × Asm.program × Asm.program) :=
  if opts.flags.option_g then none else
  match compileWide opts name c temps late with
  | none => none
  | some (p', p) =>
    match expand opts (withImports c.tr (importsOf c.tr)) p', expand opts c.tr p with
    | .ok q', .ok q =>
      if restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧ check p' then some (p', q', q)
      else none
    | _, _ => none

/-- With a static bound on the stack. -/
def compileStaticRaw (opts : Pipeline.Options) (name : String) (c : Capture) (temps : Bool := false) :
    Option (Asm.program × Asm.program × Asm.program) :=
  compileMarked AsmexpandProof.Static.staticCheck opts name c temps

/-- Without a bound on the stack. -/
def compileCodeRaw (opts : Pipeline.Options) (name : String) (c : Capture) (temps : Bool := false) :
    Option (Asm.program × Asm.program × Asm.program) :=
  compileMarked AsmexpandProof.Static.codeCheck opts name c temps

/-- `compileStaticRaw` for units without small copies of structures. -/
def compileStatic (opts : Pipeline.Options) (name : String) (c : Capture) (temps : Bool := false) :
    Option (Asm.program × Asm.program) :=
  (compileMarked (fun p => AsmexpandProof.Static.staticCheck p && wholeValues p) opts name c temps).map (·.2)

/-- `compileCodeRaw` for units without small copies of structures. -/
def compileCode (opts : Pipeline.Options) (name : String) (c : Capture) (temps : Bool := false) :
    Option (Asm.program × Asm.program) :=
  (compileMarked (fun p => AsmexpandProof.Static.codeCheck p && wholeValues p) opts name c temps).map (·.2)

theorem compileMarked_inv {check : Asm.program → Bool} {temps late : Bool} {p' q' q : Asm.program}
    (compiled : compileMarked check opts name c temps late = some (p', q', q)) :
    opts.flags.option_g = false ∧ ∃ p, compileWide opts name c temps late = some (p', p) ∧
      expand opts (withImports c.tr (importsOf c.tr)) p' = .ok q' ∧ expand opts c.tr p = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧ check p' = true := by
  unfold compileMarked at compiled
  split at compiled <;> try contradiction
  rename_i quiet
  split at compiled <;> try contradiction
  rename_i p' p hc
  split at compiled <;> try contradiction
  rename_i s' s hs' hs
  split at compiled <;> try contradiction
  rename_i hq
  cases compiled
  exact ⟨by simpa using quiet, p, hc, hs', hs, hq⟩

section
variable {temps : Bool} {p' q' q : Asm.program} {L : CSemantics.Objects.Library} {t : Trace} {r : Int32}

/-- **From the source to the printed Asm, for every library.** `q` is the
    driver's Asm after the expansion, and `q'` the same code with an import
    for each kind of call like `printf("%d", x)`. If the typed semantics
    gives the unit events and a result, these are the only behaviour of
    `q'`, on a stack of fixed size. The loads and stores at the marks
    copy bytes. -/
theorem compileStaticRaw_behaviors (compiled : compileStaticRaw opts name c temps = some (p', q', q))
    (h : Execution opts name text c) (hL : Honest L) (hP : Plain L.model) (run : UnitBehaves temps L.model c.typed t r) :
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      ∀ b, ProgramBehaves (Raw.semantics (AsmexpandProof.Open.meaning L) (marks p') q') b ↔ b = .Terminates t r := by
  letI := L.calls
  obtain ⟨quiet, p, hc, hs', hs, hq, check⟩ := compileMarked_inv compiled
  obtain ⟨hp, _, csem, _⟩ := compileWide_behaviors h (.library L hL) hP run hc
  obtain ⟨_, _, hp', _⟩ := compileWide_iff.mp hc
  exact ⟨p, hp, hs, hq, expanded_behaviors quiet hp' check hs' csem⟩

/-- **The same for programs without a bound on the stack**, such as recursive
    ones: the typed events and result are the only behaviour, or the
    execution runs out of stack after a part of the events. -/
theorem compileCodeRaw_behaviors (compiled : compileCodeRaw opts name c temps = some (p', q', q))
    (h : Execution opts name text c) (hL : Honest L) (hP : Plain L.model) (run : UnitBehaves temps L.model c.typed t r) :
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      ((∀ b, ProgramBehaves (Raw.semantics (AsmexpandProof.Open.meaning L) (marks p') q') b ↔ b = .Terminates t r) ∨
        ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Raw.Overflows (AsmexpandProof.Open.meaning L) (marks p') q' t₁) := by
  letI := L.calls
  obtain ⟨quiet, p, hc, hs', hs, hq, check⟩ := compileMarked_inv compiled
  obtain ⟨hp, _, csem, _⟩ := compileWide_behaviors h (.library L hL) hP run hc
  obtain ⟨_, _, hp', _⟩ := compileWide_iff.mp hc
  exact ⟨p, hp, hs, hq, expanded_or_overflows quiet hp' check hs' csem⟩

theorem whole_marked {check : Asm.program → Bool}
    (compiled : (compileMarked (fun p => check p && wholeValues p) opts name c temps).map (·.2) = some (q', q)) :
    ∃ p', compileMarked check opts name c temps = some (p', q', q) ∧ marks p' = AsmexpandProof.Raw.nowhere := by
  obtain ⟨⟨p', _⟩, hm, rfl⟩ := Option.map_eq_some_iff.mp compiled
  obtain ⟨quiet, p, hc, hs', hs, hq, checked⟩ := compileMarked_inv hm
  obtain ⟨checked, whole⟩ := Bool.and_eq_true_iff.mp checked
  refine ⟨p', ?_, marks_nowhere whole⟩
  simp only [compileMarked, quiet, hc, hs', hs, hq, checked]
  rfl

/-- **Without small copies of structures**, the expanded program runs in
    `Open.semantics`, where every step is one instruction. -/
theorem compileStatic_behaviors (compiled : compileStatic opts name c temps = some (q', q))
    (h : Execution opts name text c) (hL : Honest L) (hP : Plain L.model) (run : UnitBehaves temps L.model c.typed t r) :
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      ∀ b, ProgramBehaves (AsmexpandProof.Open.semantics (AsmexpandProof.Open.meaning L) q') b ↔
        b = .Terminates t r := by
  obtain ⟨p', marked, whole⟩ := whole_marked compiled
  have := compileStaticRaw_behaviors marked h hL hP run
  rwa [whole, AsmexpandProof.Raw.semantics_nowhere] at this

theorem compileCode_behaviors (compiled : compileCode opts name c temps = some (q', q))
    (h : Execution opts name text c) (hL : Honest L) (hP : Plain L.model) (run : UnitBehaves temps L.model c.typed t r) :
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      ((∀ b, ProgramBehaves (AsmexpandProof.Open.semantics (AsmexpandProof.Open.meaning L) q') b ↔
          b = .Terminates t r) ∨
        ∃ t₁ t₂, t = t₁ ++ t₂ ∧ AsmexpandProof.Open.Overflows (AsmexpandProof.Open.meaning L) q' t₁) := by
  obtain ⟨p', marked, whole⟩ := whole_marked compiled
  have := compileCodeRaw_behaviors marked h hL hP run
  simpa only [whole, AsmexpandProof.Raw.semantics_nowhere, AsmexpandProof.Raw.overflows_nowhere] using this

end

end LCC.Integration
