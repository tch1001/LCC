/-
  Units whose calls have arguments beyond the parameters, as with `printf`,
  from Elab to the Asm of the compiler. CompCert gives such calls no
  meaning in any of its languages. Here each kind of call has its own
  import, with a parameter for each argument, and the compiler runs on that
  program. The result differs from the compiler's code for the unit itself
  only in the names at these calls, which `compileWide` checks.
-/
import LCC.Driver.Integration.ObjectResults
import LCC.Cfrontend.C2CObjectImports
import LCC.X86.AsmexpandProof.OpenCheck
import LCC.Cparser.ObjectConsole

namespace LCC

deriving instance DecidableEq for Asm.Function
deriving instance DecidableEq for Fundef
deriving instance DecidableEq for Globvar
deriving instance DecidableEq for Globdef
deriving instance DecidableEq for Program

end LCC

namespace LCC.Integration

open Cparser Cfrontend Driver.FrontendHook Diagnostics
open Cparser.CSemantics (Objects.Model Objects.Behaves Objects.Calm Objects.allocator Objects.heap Objects.heap_other)
open C2CProof.Objects (Agrees Honest Plain special special_of_known Variant interned variantsOf widened baseAtom wideUnit wideUnit_behaviors AgreesAs)

/-- The translation with the imports `xs`. Their atoms are new ones for the
    name of the declared function. -/
def withImports (tr : Translation) (xs : List Variant) : Translation :=
  let atoms := tr.c2cState.atoms
  { tr with
    csyntax := widened tr.c2cState tr.cAst xs tr.csyntax
    c2cState := { tr.c2cState with
      atoms := { atoms with
        string_of_atom := xs.foldl (fun t x => PTree.set x.atom x.id.name t) atoms.string_of_atom
        next_atom := atoms.next_atom + xs.length } } }

/-- The imports that the calls of a unit need. -/
def importsOf (tr : Translation) : List Variant :=
  match CSemantics.Objects.names tr.cAst (interned tr.c2cState.atoms tr.cAst) with
  | some N => variantsOf tr.c2cState tr.cAst N
  | none => []

section
variable (base : Variant → Option Ident) (xs : List Variant)

/-- A direct call of an import becomes a call of the declared function. The
    signature keeps all arguments, and records the parameters as declared. -/
def restoreCall (g : Ident) (sg : Signature) : Ident × Signature :=
  match xs.find? (·.atom == g) with
  | some x => ((base x).getD g, { sg with sig_cc := x.cc })
  | none => (g, sg)

def restoreInstruction : Asm.instruction → Asm.instruction
  | .Pcall_s g sg => let (f, sg) := restoreCall base xs g sg; .Pcall_s f sg
  | .Pjmp_s g sg => let (f, sg) := restoreCall base xs g sg; .Pjmp_s f sg
  | i => i

/-- The program without the imports, with their calls restored. -/
def restore (p : Asm.program) : Asm.program :=
  { p with prog_defs := p.prog_defs.filterMap fun d =>
      if xs.any (·.atom == d.1) then none else some (d.1, match d.2 with
        | .Gfun (.Internal f) =>
            .Gfun (.Internal { f with fn_code := f.fn_code.map (restoreInstruction base xs) })
        | e => e) }
end

variable {opts : Pipeline.Options} {name text : String} {c : Capture}

/-- All static checks of a unit whose calls may have arguments beyond the
    parameters. The results are the compiler's Asm for the unit with its
    imports, whose behaviour is proved, and its Asm for the unit itself.
    The second is the first with the imports taken back. With `temps`,
    functions of the unit can return structures. Without `late` the external
    functions need not be local. -/
def compileWide (opts : Pipeline.Options) (name : String) (c : Capture) (temps : Bool := false)
    (late : Bool := true) : Option (Asm.program × Asm.program) :=
  let xs := importsOf c.tr
  let tr := withImports c.tr xs
  if unitPasses temps opts name c late && wideUnit c.tr.c2cState c.tr.cAst xs tr.csyntax then
    match traceResult opts tr, traceResult opts c.tr with
    | .ok p', .ok p =>
      if restore (baseAtom c.tr.c2cState c.tr.cAst) xs p' = p then some (p', p) else none
    | _, _ => none
  else none

theorem compileWide_iff {p' p : Asm.program} {temps late : Bool} :
    compileWide opts name c temps late = some (p', p) ↔ unitPasses temps opts name c late ∧
      wideUnit c.tr.c2cState c.tr.cAst (importsOf c.tr) (withImports c.tr (importsOf c.tr)).csyntax ∧
      traceResult opts (withImports c.tr (importsOf c.tr)) = .ok p' ∧ traceResult opts c.tr = .ok p ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) p' = p := by
  unfold compileWide
  dsimp only
  constructor
  · intro h
    split at h <;> try contradiction
    rename_i hs
    simp only [Bool.and_eq_true] at hs
    split at h <;> try contradiction
    rename_i h₁ h₂
    split at h <;> try contradiction
    rename_i h₃
    cases h
    exact ⟨hs.1, hs.2, h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    simp only [h₁, h₂, h₃, h₄, h₅, Bool.and_self, if_true]

/-- A result of the compiler for a Csyntax program with one behaviour. -/
theorem traceResult_behaviors [ExternalCalls] {tr : Translation} {p : Asm.program}
    (h : traceResult opts tr = .ok p) {t : Trace} {r : Int32}
    (csem : ∀ b, ProgramBehaves (Csem.semantics tr.csyntax) b ↔ b = .Terminates t r) :
    ∀ b, ProgramBehaves (Asm.semantics p) b ↔ b = .Terminates t r := by
  letI : CompilerOptions := Clflags.compilerOptions opts.flags
  have back := Pipeline.compile_csyntaxTrace_correct tr.csyntax tr.c2cState.atoms opts
    tr.c2cState.decl_atom (allocator tr) h
  have only : ∀ b, ProgramBehaves (Asm.semantics p) b → b = .Terminates t r := fun b hb =>
    (csem b).mp (backward_simulation_same_safe_behavior back
      (fun b hb => by rw [(csem b).mp hb]; trivial) hb)
  obtain ⟨b, hb⟩ := program_behaves_exists (Asm.semantics p)
  exact fun b' => ⟨only b', fun eq => by rw [eq, ← only b hb]; exact hb⟩

/-- `compileWide_behaviors` for functions that need not be local. -/
theorem compileWide_runs [ExternalCalls] (h : Execution opts name text c) {X : Objects.Model} {calm : Objects.Calm}
    (hX : AgreesAs X calm) (hP : Plain X) {temps late : Bool} (hl : late = true → X.Local) {t : Trace} {r : Int32}
    (run : UnitBehaves temps X c.typed t r)
    {p' p : Asm.program} (compiled : compileWide opts name c temps late = some (p', p)) :
    traceResult opts c.tr = .ok p ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) p' = p ∧
      (∀ b, ProgramBehaves (Csem.semantics (withImports c.tr (importsOf c.tr)).csyntax) b ↔
        b = .Terminates t r) ∧
      ∀ b, ProgramBehaves (Asm.semantics p') b ↔ b = .Terminates t r := by
  obtain ⟨passes, unit, h₁, h₂, h₃⟩ := compileWide_iff.mp compiled
  have csem := wideUnit_behaviors unit hX (.inr hP) (h.unit_runs passes hX.natural hl run)
  exact ⟨h₂, h₃, csem, traceResult_behaviors h₁ csem⟩

/-- **A unit with calls like `printf("%d", x)`.** With an import for each
    kind of such a call, Csem under every evaluation order and the Asm of
    the compiler have exactly the typed events and result. The compiler's
    Asm for the unit itself is the same code, with the declared names. -/
theorem compileWide_behaviors [ExternalCalls] (h : Execution opts name text c) {X : Objects.Model}
    (hX : Agrees X) (hP : Plain X) {temps : Bool} {t : Trace} {r : Int32}
    (run : UnitBehaves temps X c.typed t r)
    {p' p : Asm.program} (compiled : compileWide opts name c temps = some (p', p)) :
    traceResult opts c.tr = .ok p ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) p' = p ∧
      (∀ b, ProgramBehaves (Csem.semantics (withImports c.tr (importsOf c.tr)).csyntax) b ↔
        b = .Terminates t r) ∧
      ∀ b, ProgramBehaves (Asm.semantics p') b ↔ b = .Terminates t r :=
  compileWide_runs h hX hP (fun _ => hX.local_) run compiled

/-! ## Models that do not look at declared types -/

theorem plain_library {L : CSemantics.Objects.Library}
    (h : ∀ name sg sg' as, special name = false → sg.sig_res = sg'.sig_res → L name sg as = L name sg' as) :
    Plain L.model := by
  intro name sg sg' vs m hn hr
  unfold CSemantics.Objects.Library.model
  rw [hr]
  simp only [h name sg sg' _ hn hr]

theorem special_known {name : String} (h : special name = false) (sg : Signature) :
    lookup_builtin_function name sg = none := by
  cases hf : lookup_builtin_function name sg with
  | none => rfl
  | some f => rw [special_of_known hf] at h; contradiction

/-- `malloc` and `free` are not among these functions. -/
theorem plain_heap {X : Objects.Model} (h : Plain X) : Plain (Objects.heap X) := by
  intro name sg sg' vs m hn hr
  have hf : ¬ C2CProof.Objects.allocating name := fun ha => by simp [special, ha] at hn
  rw [C2CProof.Objects.allocating_iff, not_or] at hf
  simp only [Objects.heap_other hf.1 hf.2]
  exact h name sg sg' vs m hn hr

theorem plain_allocator {X : Objects.Model} (h : Plain X) : Plain (Objects.allocator X) := by
  intro name sg sg' vs m hn hr
  have := plain_heap h name sg sg' vs m hn hr
  simp only [Objects.allocator, this]

/-- Builtin functions do not matter here. -/
theorem plain_builtins {L : CSemantics.Objects.Library}
    (h : ∀ name sg sg' as, special name = false → sg.sig_res = sg'.sig_res → L name sg as = L name sg' as) :
    Plain L.builtins.model := by
  refine plain_library fun name sg sg' as hn hr => ?_
  have hc : CSemantics.Objects.builtinNames.contains name = false := by
    unfold special at hn
    simp only [Bool.or_eq_false_iff] at hn
    exact hn.1.1.2
  simp only [CSemantics.Objects.Library.builtins, special_known hn, hc]
  exact h name sg sg' as hn hr

theorem console_types (name : String) (sg sg' : Signature) (as : List CSemantics.Objects.Arg)
    (_ : special name = false) (hr : sg.sig_res = sg'.sig_res) :
    CSemantics.Objects.Console.library name sg as = CSemantics.Objects.Console.library name sg' as := by
  have ha : ∀ n o, CSemantics.Objects.Console.answer sg n o = CSemantics.Objects.Console.answer sg' n o := by
    intro n o
    unfold CSemantics.Objects.Console.answer
    rw [hr]
  unfold CSemantics.Objects.Console.library
  simp only [ha]

theorem plain_console : Plain CSemantics.Objects.Console.library.model := plain_library console_types

/-- The console functions with all builtin functions. -/
def console : CSemantics.Objects.Library := CSemantics.Objects.Console.library.builtins

theorem plain_console_builtins : Plain console.model := plain_builtins console_types

theorem agrees_console : @Agrees console.calls console.model := .builtins _

/-- The console functions alone. -/
theorem honest_console : Honest CSemantics.Objects.Console.library := by
  refine .of_fail fun name sg as h => ?_
  unfold CSemantics.Objects.Console.library
  split <;> first | rfl | exact absurd h (by decide)

/-! ## After the expansion -/

/-- The programs of `compileWide` after the expansion of pseudo
    instructions. The second one is what the driver prints. The check runs
    the first one before and after the expansion, with the external
    functions of the library `L`. -/
def compileWideExpanded (L : CSemantics.Objects.Library) (opts : Pipeline.Options) (name : String)
    (c : Capture) (fuel : Nat) (temps : Bool := false) : Option (Asm.program × Asm.program) :=
  if opts.flags.option_g then none else
  match compileWide opts name c temps with
  | none => none
  | some (p', p) =>
    match expand opts (withImports c.tr (importsOf c.tr)) p', expand opts c.tr p with
    | .ok q', .ok q =>
      if restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
          AsmexpandProof.Open.openCheck (AsmexpandProof.Open.meaning L) fuel p' q' then some (q', q)
      else none
    | _, _ => none

/-- **From the source to the printed Asm, with calls like `printf("%d", x)`.**
    `q` is the driver's Asm after the expansion, and `q'` the same code with
    an import for each kind of call. The only behaviour of `q'` is the
    typed one, when the external functions are those of the library. -/
theorem compileWideExpanded_behaviors {L : CSemantics.Objects.Library} (h : Execution opts name text c)
    (hL : Honest L) (hP : Plain L.model) {temps : Bool} {t : Trace} {r : Int32}
    (run : UnitBehaves temps L.model c.typed t r) {fuel : Nat} {q' q : Asm.program}
    (compiled : compileWideExpanded L opts name c fuel temps = some (q', q)) :
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      ∀ b, ProgramBehaves (AsmexpandProof.Open.semantics (AsmexpandProof.Open.meaning L) q') b ↔
        b = .Terminates t r := by
  letI := L.calls
  unfold compileWideExpanded at compiled
  split at compiled <;> try contradiction
  split at compiled <;> try contradiction
  rename_i p' p hc
  split at compiled <;> try contradiction
  rename_i s' s hs' hs
  split at compiled <;> try contradiction
  rename_i hq
  cases compiled
  obtain ⟨hp, _, _, asm⟩ := compileWide_behaviors h (.library L hL) hP run hc
  obtain ⟨t', r', hb, open_⟩ :=
    AsmexpandProof.Open.openCheck_behaviors (AsmexpandProof.Open.meets_library L) hq.2
  cases (asm _).mp hb
  exact ⟨p, hp, hs, hq.1, open_⟩

end LCC.Integration
