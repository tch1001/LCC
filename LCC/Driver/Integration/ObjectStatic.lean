/-
  From C text to the printed assembly without running the program.

  `compileWideExpanded` runs the program to validate the expansion.
  `compileStatic` asks for a static check of the Asm instead, which bounds
  the stack, and the expansion is proved for every accepted program. The
  external functions are not an input of the compiler. The theorem holds
  for every library.
-/
import LCC.Driver.ExpandedCompiler
import LCC.Driver.Integration.ObjectWide

namespace LCC.Integration

open Cparser Cfrontend Driver.FrontendHook Diagnostics
open Cparser.CSemantics (Objects.Behaves)
open C2CProof.Objects (Honest Plain baseAtom)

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

/-- **The expanded program behaves like the source**, for a Csyntax program
    with one behaviour. -/
theorem expanded_behaviors {L : CSemantics.Objects.Library} {tr : Translation} {p q : Asm.program}
    (quiet : opts.flags.option_g = false) (compiled : traceResult opts tr = .ok p)
    (check : AsmexpandProof.Static.staticCheck p = true) (exp : expand opts tr p = .ok q) {t : Trace} {r : Int32}
    (csem : ∀ b, ProgramBehaves (@Csem.semantics L.calls tr.csyntax) b ↔ b = .Terminates t r) :
    ∀ b, ProgramBehaves (AsmexpandProof.Open.semantics (AsmexpandProof.Open.meaning L) q) b ↔ b = .Terminates t r := by
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  letI : SelectOp.SymbolRelocationOracle := ⟨Pipeline.symbolIsRelocatable opts tr.c2cState.decl_atom⟩
  letI : Selection.IfConversionHeuristic := Backend.Selectionaux.mkIfConversionHeuristic
    { option_fifconversion := opts.flags.option_fifconversion
      option_Obranchless := opts.flags.option_Obranchless }
  letI : Inlining.InliningOracle :=
    Inliningaux.mkInliningOracle { flags := opts.flags, atoms := tr.c2cState.decl_atom }
  letI : Allocation.RegallocOracle := ⟨Regalloc.regalloc_with_config (allocator tr)⟩
  letI : Asmexpandaux.InternStringOracle := Atoms.Table.toOracle tr.c2cState.atoms
  have back := ExpandedCompiler.backward L (show debug () = false from quiet) (traceResult_chain compiled) check exp
  have only : ∀ b, ProgramBehaves (AsmexpandProof.Open.semantics (AsmexpandProof.Open.meaning L) q) b →
      b = .Terminates t r := fun b hb =>
    (csem b).mp (backward_simulation_same_safe_behavior back (fun b hb => by rw [(csem b).mp hb]; trivial) hb)
  obtain ⟨b, hb⟩ := program_behaves_exists (AsmexpandProof.Open.semantics (AsmexpandProof.Open.meaning L) q)
  exact fun b' => ⟨only b', fun eq => by rw [eq, ← only b hb]; exact hb⟩

/-- The programs of `compileWide` after the expansion, if the code passes
    the static check. The second one is what the driver prints. With
    `temps`, functions of the unit can return structures. -/
def compileStatic (opts : Pipeline.Options) (name : String) (c : Capture) (temps : Bool := false) :
    Option (Asm.program × Asm.program) :=
  if opts.flags.option_g then none else
  match compileWide opts name c temps with
  | none => none
  | some (p', p) =>
    match expand opts (withImports c.tr (importsOf c.tr)) p', expand opts c.tr p with
    | .ok q', .ok q =>
      if restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
          AsmexpandProof.Static.staticCheck p' then some (q', q)
      else none
    | _, _ => none

/-- **From the source to the printed Asm, for every library.** `q` is the
    driver's Asm after the expansion, and `q'` the same code with an import
    for each kind of call like `printf("%d", x)`. If the typed semantics
    gives the unit events and a result, these are the only behaviour of
    `q'`, on a stack of fixed size. -/
theorem compileStatic_behaviors {temps : Bool} {q' q : Asm.program}
    (compiled : compileStatic opts name c temps = some (q', q))
    (h : Execution opts name text c) {L : CSemantics.Objects.Library} (hL : Honest L) (hP : Plain L.model)
    {t : Trace} {r : Int32} (run : UnitBehaves temps L.model c.typed t r) :
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      ∀ b, ProgramBehaves (AsmexpandProof.Open.semantics (AsmexpandProof.Open.meaning L) q') b ↔
        b = .Terminates t r := by
  letI := L.calls
  unfold compileStatic at compiled
  split at compiled <;> try contradiction
  rename_i quiet
  split at compiled <;> try contradiction
  rename_i p' p hc
  split at compiled <;> try contradiction
  rename_i s' s hs' hs
  split at compiled <;> try contradiction
  rename_i hq
  cases compiled
  obtain ⟨hp, _, csem, _⟩ := compileWide_behaviors h (.library L hL) hP run hc
  obtain ⟨_, _, hp', _⟩ := compileWide_iff.mp hc
  exact ⟨p, hp, hs, hq.1, expanded_behaviors (by simpa using quiet) hp' hq.2 hs' csem⟩

end LCC.Integration
