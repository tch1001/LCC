/-
  From a raw source text to the expanded Asm, for external functions that also
  write memory, such as `memcpy` and `strcpy`. The checks are those for
  programs with `malloc`, which know nothing about the functions.

  `translateAsm` ends before the expansion of CompCert's pseudo instructions
  and has a theorem for every instance of `ExternalCalls`.
-/
import LCC.Driver.Integration.HeapText
import LCC.Cparser.ObjectString

namespace LCC.Integration

open Cparser Cparser.CSemantics.Objects Cfrontend.C2CProof.Objects

/-! ## The external calls that come with a writer -/

/-- Where the functions give a value to a function that CompCert evaluates by
    itself, it is the value that CompCert has, and they leave `malloc` and
    `free` alone. As `Honest` for libraries. -/
structure HonestModel (X : Model) : Prop where
  known : ∀ (name : String) (sg : Signature) (f : builtin_function), lookup_builtin_function name sg = some f →
    ∀ (vs : List Val) (m m' : Mem) (v : Val) (Z : Log), X name sg vs m = some (v, m', Z) →
      builtin_function_sem f vs = some v ∧ m' = m ∧ Z = []
  memory : ∀ (name : String) (sg : Signature) (vs : List Val) (m : Mem), allocating name → X name sg vs m = none

theorem agrees_writer (W : Writer) (hW : HonestModel W.model) : @Agrees W.calls W.model := by
  letI := W.calls
  refine ⟨W.natural, W.local, rfl, fun {name sg _ _ _ _ _} h ge t v₁ m₁ => ?_⟩
  have other : ¬ allocating name := fun hn => by
    rw [hW.memory _ _ _ _ hn] at h
    cases h
  rw [allocating_iff, not_or] at other
  unfold extern
  rw [if_neg (by simpa using other.1), if_neg (by simpa using other.2)]
  split
  · cases hf : lookup_builtin_function name sg with
    | some f =>
      obtain ⟨hv, rfl, rfl⟩ := hW.known _ _ _ hf _ _ _ _ _ h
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
  have fails : ∀ {name sg vs m}, special name → W.model name sg vs m = none := by
    intro name sg vs m hs
    cases hm : W.model name sg vs m with
    | none => rfl
    | some r =>
      obtain ⟨as, e, X, Y, _, hr, _⟩ := Writer.model_iff.mp hm
      rw [h name sg as hs] at hr
      cases hr
  refine ⟨fun name sg f hf vs m m' v Z hm => ?_, fun name sg vs m hn => fails (by simp [special, hn])⟩
  rw [fails (special_of_known hf)] at hm
  cases hm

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

open AsmexpandProof (Write.semantics Write.Overflows Open.change)
open AsmexpandProof.Static (marks)

/-- **From raw text to expanded Asm, for all functions that read and write
    memory.** If the text returns `r` with the events `t`, then this is the
    only behavior of the expanded code, on a stack of fixed size. A call of
    the function `name` does what `W` says. The unit can also call `malloc`. -/
theorem translateHeap_writer {q' q : Asm.program} {W : Writer}
    (h : translateHeap opts env name source candidate temps = some (c, p', q', q))
    (hW : HonestModel W.model) (hP : Plain W.model) (run : Returns (linked (Cparser.CSemantics.Objects.allocator W.model) temps) env name source (r, t)) :
    (∀ b, ProgramBehaves (Write.semantics (Open.change W) (marks p') q') b ↔ b = .Terminates t r) ∧
      ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q := by
  obtain ⟨n, input, compiled⟩ := translateHeap_inv h run
  letI := W.calls
  obtain ⟨quiet, p, hc, hs', hs, -, check⟩ := compileMarked_inv compiled
  obtain ⟨hp, _, csem, _⟩ := compileWide_runs input.execution (AgreesAs.allocator (agrees_writer W hW)) (plain_allocator hP)
    (fun h => by cases h) (unitBehaves_iff.mpr ⟨n, input.typed⟩) hc
  obtain ⟨_, _, hp', _⟩ := compileWide_iff.mp hc
  exact ⟨write_expanded_behaviors quiet hp' check hs' csem, p, hp, hs⟩

/-- **The same without a bound on the stack**: this is the only behavior, or
    the execution runs out of stack after a part of the events. -/
theorem translateHeapCode_writer {q' q : Asm.program} {W : Writer}
    (h : translateHeapCode opts env name source candidate temps = some (c, p', q', q))
    (hW : HonestModel W.model) (hP : Plain W.model) (run : Returns (linked (Cparser.CSemantics.Objects.allocator W.model) temps) env name source (r, t)) :
    ((∀ b, ProgramBehaves (Write.semantics (Open.change W) (marks p') q') b ↔ b = .Terminates t r) ∨
        ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Write.Overflows (Open.change W) (marks p') q' t₁) ∧
      ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q := by
  obtain ⟨n, input, compiled⟩ := translateHeapCode_inv h run
  letI := W.calls
  obtain ⟨quiet, p, hc, hs', hs, -, check⟩ := compileMarked_inv compiled
  obtain ⟨hp, _, csem, _⟩ := compileWide_runs input.execution (AgreesAs.allocator (agrees_writer W hW)) (plain_allocator hP)
    (fun h => by cases h) (unitBehaves_iff.mpr ⟨n, input.typed⟩) hc
  obtain ⟨_, _, hp', _⟩ := compileWide_iff.mp hc
  exact ⟨write_expanded_or_overflows quiet hp' check hs' csem, p, hp, hs⟩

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
