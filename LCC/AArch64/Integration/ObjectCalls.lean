/-
  Units that call functions of other units, from the unit that Elab produced
  to expanded AArch64 assembly. With `temps`, functions of the unit can
  return structures.

  A call may have arguments beyond the parameters, as in `printf("%d", x)`. CompCert gives such calls no meaning in any of its languages.
  Here each kind of call has its own import, with a parameter for each
  argument, and the compiler runs on that program too. Its code must be the
  code for the unit itself except for the names at these calls, which
  `restore` takes back.

  Linux passes such arguments like others, and Apple passes them on the
  stack. The signature of an import therefore records how many parameters the
  function declares, as that of the call does. Units without such calls need
  no import.
-/
import LCC.AArch64.Integration.ObjectWide

namespace LCC.AArch64.Integration

open Cparser Cfrontend FrontendHook
open Cparser.CSemantics (Objects.Behaves Objects.Model Objects.Calm)
open C2CProof.Objects (Agrees AgreesAs Plain baseAtom wideUnit wideUnit_behaviors linkedUnit linkedUnit_behaviors)

deriving instance DecidableEq for Asm.Function
deriving instance DecidableEq for LCC.Fundef
deriving instance DecidableEq for LCC.Globvar
deriving instance DecidableEq for LCC.Globdef
deriving instance DecidableEq for LCC.Program

variable [abi : ABI] {opts : Options} {argv : List String} {name text : String} {c : Capture}
  {N : Int} {t : Trace} {r : Int32} {q q' : Asm.Program} {temps late : Bool}

/-- The external functions have the meaning `X`. A unit with an assignment
    like `a[i] = f()` of a structure is accepted with `late` only. Its external
    functions must be local, which `malloc` and `free` are not: they change
    the permissions of memory that the caller did not name. -/
def Serves [ExternalCalls] (X : Objects.Model) (late : Bool) : Prop :=
  ∃ calm, AgreesAs X calm ∧ (late = true → X.Local)

theorem serves [ExternalCalls] {X : Objects.Model} (h : Agrees X) : Serves X late :=
  ⟨_, h, fun _ => h.local_⟩

/-! ## Calls with the declared arguments -/

/-- All checks of the unit that C2C produced. -/
def linkedPasses (opts : Options) (name : String) (c : Capture) (temps : Bool) (p : Csyntax.program)
    (late : Bool := true) : Bool :=
  unitPasses temps opts name c late && linkedUnit c.tr.c2cState c.tr.cAst p

/-- CompCert C has exactly the typed events and result. The external calls of
    the later languages must have the meaning `X` where it is defined. -/
theorem linked_csem [ExternalCalls] (h : Execution opts name text c) {X : Objects.Model} (hX : Serves X late)
    (run : UnitBehaves temps X c.typed t r) {p : Csyntax.program} (ok : linkedPasses opts name c temps p late) :
    ∀ b, ProgramBehaves (Csem.semantics p) b ↔ b = .Terminates t r :=
  let ⟨passes, unit⟩ := Bool.and_eq_true_iff.mp ok
  let ⟨_, hX, hl⟩ := hX
  linkedUnit_behaviors unit hX (h.unit_runs passes hX.natural hl run)

/-- As `compileObjects`, for a unit that imports functions. -/
def compileLinked (opts : Options) (argv : List String) (name : String) (c : Capture) (N : Int)
    (temps : Bool := false) (late : Bool := true) : Option Asm.Program :=
  compileChecked opts argv c (linkedPasses opts name c temps c.tr.csyntax late) N

/-- The compiler up to the assembly before expansion, with the same checks. -/
def compileAsm (opts : Options) (argv : List String) (name : String) (c : Capture)
    (temps : Bool := false) (late : Bool := true) : Option Asm.Program :=
  if linkedPasses opts name c temps c.tr.csyntax late then
    (Pipeline.compile (pipeline opts argv) (Pipeline.source c.tr)).toOption
  else none

theorem compileAsm_iff :
    compileAsm opts argv name c temps late = some q ↔ linkedPasses opts name c temps c.tr.csyntax late ∧
      Pipeline.compile (pipeline opts argv) (Pipeline.source c.tr) = .ok q := by
  unfold compileAsm
  cases Pipeline.compile (pipeline opts argv) (Pipeline.source c.tr) <;>
    simp [Except.toOption]

theorem compileLinked_levels [ExternalCalls] (h : Execution opts name text c) {X : Objects.Model}
    (hX : Serves X late) (run : UnitBehaves temps X c.typed t r)
    (compiled : compileLinked opts argv name c N temps late = some q) :
    Levels (pipeline opts argv) (Pipeline.source c.tr) N (.Terminates t r) q :=
  let ⟨ok, compiled⟩ := compileChecked_iff.mp compiled
  levels trivial (linked_csem h hX run ok) compiled

theorem compileAsm_levels [ExternalCalls] (h : Execution opts name text c) {X : Objects.Model}
    (hX : Serves X late) (run : UnitBehaves temps X c.typed t r)
    (compiled : compileAsm opts argv name c temps late = some q) :
    AsmLevels (pipeline opts argv) (Pipeline.source c.tr) (.Terminates t r) q :=
  let ⟨ok, compiled⟩ := compileAsm_iff.mp compiled
  asmLevels trivial (linked_csem h hX run ok) compiled

/-! ## Calls with more arguments -/

/-- The unit with its imports, as an input of the compiler. -/
def wideSource (tr : Translation) : Pipeline.Source := Pipeline.source (withImports tr (importsOf tr))

/-- The result of `stage` for the unit with its imports and for the unit
    itself, with all static checks. -/
def compileWide (stage : Pipeline.Source → Except String Asm.Program) (opts : Options)
    (name : String) (c : Capture) (temps : Bool := false) (late : Bool := true) :
    Option (Asm.Program × Asm.Program) :=
  let xs := importsOf c.tr
  if unitPasses temps opts name c late && wideUnit c.tr.c2cState c.tr.cAst xs (wideSource c.tr).program then
    match stage (wideSource c.tr), stage (Pipeline.source c.tr) with
    | .ok q', .ok q =>
      if restore (baseAtom c.tr.c2cState c.tr.cAst) xs q' = q then some (q', q) else none
    | _, _ => none
  else none

theorem compileWide_iff {stage : Pipeline.Source → Except String Asm.Program} :
    compileWide stage opts name c temps late = some (q', q) ↔ unitPasses temps opts name c late ∧
      wideUnit c.tr.c2cState c.tr.cAst (importsOf c.tr) (wideSource c.tr).program ∧
      stage (wideSource c.tr) = .ok q' ∧ stage (Pipeline.source c.tr) = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q := by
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

variable [ExternalCalls] {X : Objects.Model}

/-- CompCert C with the imports has exactly the typed events and result. -/
theorem wide_csem (h : Execution opts name text c) (hX : Serves X late) (hP : Plain X)
    (run : UnitBehaves temps X c.typed t r) (passes : unitPasses temps opts name c late)
    (unit : wideUnit c.tr.c2cState c.tr.cAst (importsOf c.tr) (wideSource c.tr).program) :
    ∀ b, ProgramBehaves (Csem.semantics (wideSource c.tr).program) b ↔ b = .Terminates t r :=
  let ⟨_, hX, hl⟩ := hX
  wideUnit_behaviors unit hX (.inr hP) (h.unit_runs passes hX.natural hl run)

/-- **A unit with calls like `printf("%d", x)`, to expanded assembly.** `q` is
    the compiler's code for the unit, and `q'` the same code with an import
    for each kind of such a call. `q'` has exactly the typed events and result. -/
theorem compileWide_levels (h : Execution opts name text c) (hX : Serves X late) (hP : Plain X)
    (run : UnitBehaves temps X c.typed t r)
    (compiled : compileWide (Pipeline.expanded (pipeline opts argv) · N) opts name c temps late = some (q', q)) :
    Pipeline.expanded (pipeline opts argv) (Pipeline.source c.tr) N = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      Levels (pipeline opts argv) (wideSource c.tr) N (.Terminates t r) q' := by
  obtain ⟨passes, unit, h₁, h₂, h₃⟩ := compileWide_iff.mp compiled
  exact ⟨h₂, h₃, levels trivial (wide_csem h hX hP run passes unit) h₁⟩

/-- The same up to the assembly before expansion. -/
theorem compileWideAsm_levels (h : Execution opts name text c) (hX : Serves X late) (hP : Plain X)
    (run : UnitBehaves temps X c.typed t r)
    (compiled : compileWide (Pipeline.compile (pipeline opts argv)) opts name c temps late = some (q', q)) :
    Pipeline.compile (pipeline opts argv) (Pipeline.source c.tr) = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      AsmLevels (pipeline opts argv) (wideSource c.tr) (.Terminates t r) q' := by
  obtain ⟨passes, unit, h₁, h₂, h₃⟩ := compileWide_iff.mp compiled
  exact ⟨h₂, h₃, asmLevels trivial (wide_csem h hX hP run passes unit) h₁⟩

end LCC.AArch64.Integration
