/-
  From a raw source text to CompCert's Asm, for external functions that also
  write memory, such as `memcpy` and `strcpy`. The Asm here is that of
  CompCert's theorem, before the expansion of its pseudo instructions. The
  later stages (`ObjectText`) know only functions that read memory.
-/
import LCC.Driver.Integration.ObjectText
import LCC.Cparser.ObjectString

namespace LCC.Integration

open Cparser Cparser.CSemantics.Objects Cfrontend.C2CProof.Objects

/-! ## The external calls that come with a writer -/

/-- Where the functions give a value to a function that CompCert evaluates by
    itself, it is the value that CompCert has. As `Honest` for libraries. -/
def HonestModel (X : Model) : Prop := ∀ (name : String) (sg : Signature) (f : builtin_function),
  lookup_builtin_function name sg = some f → ∀ (vs : List Val) (m m' : Mem) (v : Val) (Z : Log),
    X name sg vs m = some (v, m', Z) → builtin_function_sem f vs = some v ∧ m' = m ∧ Z = []

theorem agrees_writer (W : Writer) (hW : HonestModel W.model) : @Agrees W.calls W.model := by
  letI := W.calls
  refine ⟨W.natural, W.local, fun {name sg _ _ _ _ _} h ge t v₁ m₁ => ?_⟩
  unfold extern
  split
  · cases hf : lookup_builtin_function name sg with
    | some f =>
      obtain ⟨hv, rfl, rfl⟩ := hW _ _ _ hf _ _ _ _ _ h
      simp only [external_call, builtin_or_external_sem, hf]
      constructor
      · intro hs
        cases hs with
        | intro _ _ hw => exact ⟨rfl, Option.some.inj (hw.symm.trans hv), rfl⟩
      · rintro ⟨rfl, rfl, rfl⟩
        exact .intro _ _ _ hv
    | none =>
      simp only [external_call, builtin_or_external_sem, hf]
      exact known h (ge := ge)
  · exact known h (ge := ge)
where
  known {name : String} {sg : Signature} {vs : List Val} {m m' : Mem} {v : Val} {Z : Log}
      (h : W.model name sg vs m = some (v, m', Z)) {ge : Senv.T} {t : Trace} {v₁ : Val} {m₁ : Mem} :
      W.sem name sg ge vs m t v₁ m₁ ↔ t = events Z ∧ v₁ = v ∧ m₁ = m' := by
    refine ⟨?_, ?_⟩
    · rintro ⟨Z', h', rfl⟩
      rw [h] at h'; cases h'
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨_, h, rfl⟩

theorem plain_writer {W : Writer}
    (h : ∀ name sg sg' as, special name = false → sg.sig_res = sg'.sig_res → W name sg as = W name sg' as) :
    Plain W.model := by
  intro name sg sg' vs m hn hr
  unfold Writer.model
  rw [hr]
  simp only [h name sg sg' _ hn hr]

/-- A writer that leaves the builtin functions alone. -/
theorem honest_of_fail {W : Writer} (h : ∀ name sg as, special name → W name sg as = .fail) :
    HonestModel W.model := by
  intro name sg f hf vs m m' v Z hm
  obtain ⟨as, e, X, Y, _, hr, _⟩ := Writer.model_iff.mp hm
  rw [h name sg as (special_of_known hf)] at hr
  cases hr

/-! ## From the text -/

namespace Source

variable {opts : Pipeline.Options} {env : Preprocess.Env} {name source candidate : String}
  {t : Trace} {r : Int32} {c : Capture} {p' p : Asm.program} {temps : Bool}

/-- All checks up to the compiler's Asm. Nothing runs. The second program is
    the output of the compiler, and the first one the same code with an import for
    each kind of call of a function with variable arguments. -/
def translateAsm (opts : Pipeline.Options) (env : Preprocess.Env) (name source candidate : String)
    (temps : Bool := false) : Option (Capture × Asm.program × Asm.program) := do
  let c ← scan (linked Model.none temps) opts env name source candidate
  return (c, ← compileWide opts name c temps)

/-- **From raw text to CompCert's Asm, for all external functions.** `X` says
    what the external functions do in the source. The instance of
    `ExternalCalls`, a parameter of CompCert's semantics, agrees with it where
    it is defined. If the text returns `r` with the events `t`, then this is
    the only behavior of the compiler's Asm. -/
theorem translateAsm_correct [ExternalCalls] {X : Model}
    (h : translateAsm opts env name source candidate temps = some (c, p', p))
    (hX : Agrees X) (hP : Plain X) (run : Returns (linked X temps) env name source (r, t)) :
    (∀ b, ProgramBehaves (Asm.semantics p') b ↔ b = .Terminates t r) ∧ traceResult opts c.tr = .ok p ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) p' = p := by
  simp only [translateAsm, bind, pure, Option.bind_eq_some_iff] at h
  obtain ⟨c', h, _, compiled, eq⟩ := h
  cases eq
  obtain ⟨n, input⟩ := scan_input ((scan_congr (L := linked X temps) (L' := linked Model.none temps) rfl).trans h) run
  obtain ⟨trace, restored, _, asm⟩ :=
    compileWide_behaviors input.execution hX hP (unitBehaves_iff.mpr ⟨n, input.typed⟩) compiled
  exact ⟨asm, trace, restored⟩

/-- The same for functions that read and write memory. -/
theorem translateAsm_writer {W : Writer} (h : translateAsm opts env name source candidate temps = some (c, p', p))
    (hW : HonestModel W.model) (hP : Plain W.model) (run : Returns (linked W.model temps) env name source (r, t)) :
    letI := W.calls
    ∀ b, ProgramBehaves (Asm.semantics p') b ↔ b = .Terminates t r :=
  letI := W.calls
  (translateAsm_correct h (agrees_writer W hW) hP run).1

end Source

/-! ## The functions of `string.h` and the console -/

theorem strings_types (name : String) (sg sg' : Signature) (as : List Arg)
    (hn : special name = false) (hr : sg.sig_res = sg'.sig_res) :
    Strings.console name sg as = Strings.console name sg' as := by
  have number : ∀ n, Strings.number sg n = Strings.number sg' n := by
    intro n
    unfold Strings.number Console.answer
    rw [hr]
  unfold Strings.console Strings.writer
  simp only [number, Library.writer, console_types name sg sg' _ hn hr]

theorem plain_strings : Plain Strings.console.model := plain_writer strings_types

theorem honest_strings : HonestModel Strings.console.model := by
  refine honest_of_fail fun name sg as h => ?_
  unfold Strings.console Strings.writer
  split <;> first | exact absurd h (by decide) | skip
  unfold Library.writer Console.library
  split <;> first | rfl | exact absurd h (by decide)

/-- The external calls of CompCert with these functions agree with the source. -/
theorem agrees_strings : @Agrees Strings.console.calls Strings.console.model :=
  agrees_writer _ honest_strings

end LCC.Integration
