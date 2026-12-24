/-
  The stack that a program needs, found by running its Mach form with a
  library of external functions. This works for recursive programs, but only
  for those that end. It replaces the premise `Pipeline.FitsStack`.
-/
import LCC.AArch64.Cexec
import LCC.AArch64.Integration.ObjectCalls
import LCC.AArch64.StackRun

namespace LCC.AArch64.Integration
open Cparser.CSemantics (Objects.Model Objects.Calm)
open Cfrontend.C2CProof.Objects (AgreesAs Plain baseAtom extern special allocating allocating_iff)

namespace Stack

/-- Cexec's functions take the state of the outside world and return it
    unchanged for calls without events. -/
def idle : World := ⟨fun _ _ _ => none, fun _ _ _ _ => none, fun _ _ _ _ _ => none, []⟩

def result : Option (World × Trace × Val × Mem) → Option (Val × Mem) := Option.map (·.2.2)

variable [abi : ABI]

/-- The effect of external functions with the meaning `X`. Volatile accesses
    are missing, as their results come from the outside. -/
def answer (X : Objects.Model) (ef : ExternalFunction) (vs : List Val) (m : Mem) : Option (Val × Mem) :=
  let model name sg := (X name sg vs m).map fun (v, m', _) => (v, m')
  let builtin name sg := match lookup_builtin_function name sg with
    | some f => (builtin_function_sem f vs).map (·, m)
    | none => if special name && !allocating name then model name sg else none
  match ef with
  | .EF_external name sg => if special name then none else model name sg
  | .EF_builtin name sg | .EF_runtime name sg => builtin name sg
  | .EF_malloc => result (Cexec.do_ef_malloc idle vs m)
  | .EF_free => result (Cexec.do_ef_free idle vs m)
  | .EF_memcpy size align => result (Cexec.do_ef_memcpy size align idle vs m)
  | .EF_annot .. | .EF_debug .. => some (.Vundef, m)
  | .EF_annot_val .. => match vs with
    | [v] => some (v, m)
    | _ => none
  | .EF_vload .. | .EF_vstore .. | .EF_inline_asm .. => none

omit abi in
theorem alloc_size (sz : Ptrofs) : Cexec.do_alloc_size (Vptrofs sz) = some sz := by
  simp [Cexec.do_alloc_size, LCC.Archi.ptr64, Vptrofs, POfs.of_int64_eq, POfs.to_int64_eq]

/-- A function without memory of its own. -/
theorem extern_other {name : String} {sg : Signature} (h : allocating name = false) :
    extern name sg = if special name then .EF_builtin name sg else .EF_external name sg := by
  simp only [allocating, Bool.or_eq_false_iff] at h
  simp only [extern, h.1, h.2, Bool.false_eq_true, if_false]

theorem answer_only [ExternalCalls] {X : Objects.Model} {calm : Objects.Calm} (hX : AgreesAs X calm) {ef : ExternalFunction} {ge : Senv.T}
    {vs : List Val} {m m' : Mem} {t : Trace} {v : Val} {r : Val × Mem} (call : external_call ef ge vs m t v m')
    (h : answer X ef vs m = some r) : r = (v, m') := by
  have model : ∀ {name sg}, external_call (extern name sg) ge vs m t v m' →
      (X name sg vs m).map (fun (v, m', _) => (v, m')) = some r → r = (v, m') := by
    intro name sg call h
    obtain ⟨⟨v₁, m₁, Z⟩, hx, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl, rfl⟩ := (hX.calls hx ge t v m').mp call
    exact h.symm
  have builtin : ∀ {name sg}, builtin_or_external_sem name sg ge vs m t v m' →
      (match lookup_builtin_function name sg with
        | some f => (builtin_function_sem f vs).map (·, m)
        | none => if special name && !allocating name then (X name sg vs m).map fun (v, m', _) => (v, m') else none) = some r →
      r = (v, m') := by
    intro name sg call h
    cases hf : lookup_builtin_function name sg with
    | some f =>
      simp only [builtin_or_external_sem, hf] at h call
      cases call with
      | intro _ _ sem =>
        rw [sem] at h
        cases h
        rfl
    | none =>
      simp only [hf] at h
      split at h <;> try contradiction
      rename_i known
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at known
      exact model (name := name) (sg := sg) (by rw [extern_other known.2, if_pos known.1]; exact call) h
  cases ef with
  | EF_external name sg =>
    simp only [answer] at h
    split at h <;> try contradiction
    rename_i other
    have none : allocating name = false := by
      cases h : allocating name with
      | false => rfl
      | true => exact absurd (by simp [special, h]) other
    exact model (name := name) (sg := sg) (by rw [extern_other none, if_neg other]; exact call) h
  | EF_builtin name sg => exact builtin call h
  | EF_runtime name sg => exact builtin call h
  | EF_malloc =>
    cases call with
    | intro sz _ _ _ _ ha hs =>
      simp only [answer, Cexec.do_ef_malloc, alloc_size, ha, hs, bind, Option.bind, result, Option.map_some] at h
      cases h
      rfl
  | EF_free =>
    cases call with
    | ptr _ _ _ _ _ hl hf =>
      simp only [answer, Cexec.do_ef_free, alloc_size, hl, hf, bind, Option.bind, result, Option.map_some] at h
      cases h
      rfl
    | null =>
      simp only [answer, Cexec.do_ef_free, Vnullptr, LCC.Archi.ptr64, result] at h
      cases h
      rfl
  | EF_memcpy size align =>
    cases call with
    | intro _ _ _ _ _ _ _ _ _ _ _ _ _ hl hs =>
      simp only [answer, Cexec.do_ef_memcpy, result] at h
      split at h
      · simp only [hl, hs, bind, Option.bind, Option.map_some] at h
        cases h
        rfl
      · contradiction
  | EF_annot => cases call; cases h; rfl
  | EF_debug => cases call; cases h; rfl
  | EF_annot_val => cases call; cases h; rfl
  | EF_vload | EF_vstore | EF_inline_asm => cases h

/-- The stack that the unit needs if external functions have the meaning `X`,
    with the part for library functions, if it ends in so many steps. -/
def need [Caller] (X : Objects.Model) (steps : Nat) (o : Pipeline.Options) (s : Pipeline.Source) : Option Int := do
  let linear ← (Pipeline.withOracles o s Compiler.lower).toOption
  match Stacking.transf_program (abi := ⟨o.abi⟩) linear with
  | .ok mach => return (← Expand.stackPeak o.abi (Pipeline.symbols o s) (answer X) steps mach) + Expanded.libraryStack
  | .error _ => none

theorem need_fits [Caller] [ExternalCalls] {X : Objects.Model} {late : Bool} (hX : Serves X late) {steps : Nat} {o : Pipeline.Options}
    {s : Pipeline.Source} {N b : Int} (ho : o.abi = abi.kind) (h : need X steps o s = some b) (le : b ≤ N) :
    0 ≤ N ∧ Pipeline.FitsStack o s N := by
  obtain ⟨_, hX, -⟩ := hX
  have : abi = ⟨o.abi⟩ := by rw [ho]
  subst this
  letI : ABI := ⟨o.abi⟩
  unfold need at h
  obtain ⟨linear, hl, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i mach hm
  obtain ⟨peak, hp, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have := show 0 ≤ Expanded.libraryStack by decide
  have fits := Expand.stackPeak_fits (N := N - Expanded.libraryStack) (answer_only hX) hp (by omega)
  refine ⟨by omega, fun linear' hl' mach' hm' => ?_⟩
  rw [hl'] at hl
  cases hl
  rw [hm'] at hm
  cases hm
  exact fits.2

end Stack

variable [abi : ABI] {opts : FrontendHook.Options} {argv : List String} {name text : String} {c : Capture} {N : Int} {t : Trace} {r : Int32}
  {q q' : Asm.Program} {temps late : Bool} {steps : Nat} {X : Objects.Model}

/-- As `compileWide` for expanded code and `N` bytes of stack. A run of the
    unit's Mach form shows that they are enough. -/
def compileRun (X : Objects.Model) (opts : FrontendHook.Options) (argv : List String) (name : String) (c : Capture)
    (steps : Nat) (N : Int) (temps : Bool := false) (late : Bool := true) : Option (Asm.Program × Asm.Program) := do
  guard (N % 16 = 0 ∧ N ≤ POfs.max_unsigned)
  let code ← compileWide (Pipeline.unbounded (pipeline opts argv)) opts name c temps late
  guard ((← Stack.need X steps (pipeline opts argv) (wideSource c.tr)) ≤ N)
  return code

omit abi in
theorem guarded {P : Prop} [Decidable P] {u : Unit} (h : (guard P : Option Unit) = some u) : P := by
  unfold guard at h
  split at h
  · assumption
  · contradiction

/-- **As `compileWide_levels` for all programs that end**, with recursion and
    calls through pointers. -/
theorem compileRun_levels [ExternalCalls] (h : Execution opts name text c) (hX : Serves X late) (hP : Plain X)
    (run : UnitBehaves temps X c.typed t r) (compiled : compileRun X opts argv name c steps N temps late = some (q', q)) :
    Pipeline.unbounded (pipeline opts argv) (Pipeline.source c.tr) = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      Levels (pipeline opts argv) (wideSource c.tr) N (.Terminates t r) q' := by
  obtain ⟨_, size, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨code, wide, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨b, hb, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, le, eq⟩ := Option.bind_eq_some_iff.mp compiled
  cases eq
  obtain ⟨passes, unit, h₁, h₂, h₃⟩ := compileWide_iff.mp wide
  obtain ⟨al, small⟩ := guarded size
  obtain ⟨pos, fits⟩ := Stack.need_fits hX rfl hb (guarded le)
  obtain ⟨p, before, expansion⟩ := Pipeline.unbounded_inv h₁
  have csem := wide_csem h hX hP run passes unit
  exact ⟨h₂, h₃, csem,
    ⟨p, before, expansion, fun rel => (Pipeline.compile_refines rel before).exact trivial csem⟩,
    fun rel => (Pipeline.unbounded_refines rel h₁ al pos small fits).exact trivial csem⟩

end LCC.AArch64.Integration
