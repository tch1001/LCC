/-
  The stack that a program needs, found by running its Mach form with a
  library of external functions. This works for recursive programs, but only
  for those that end. It replaces the premise `Pipeline.FitsStack`.
-/
import LCC.AArch64.Cexec
import LCC.AArch64.Cparser.ObjectBuiltin
import LCC.AArch64.PipelineProof
import LCC.AArch64.StackRun

namespace LCC.AArch64.Integration.Stack
open Cparser.CSemantics (Objects.Library)

/-- Cexec's functions take the state of the outside world and return it
    unchanged for calls without events. -/
def idle : World := ⟨fun _ _ _ => none, fun _ _ _ _ => none, fun _ _ _ _ _ => none, []⟩

def result : Option (World × Trace × Val × Mem) → Option (Val × Mem) := Option.map (·.2.2)

variable [ABI]

/-- The effect of external functions with library `L`. Volatile accesses are
    missing, as their results come from the outside. -/
def answer (L : Objects.Library) (ef : ExternalFunction) (vs : List Val) (m : Mem) : Option (Val × Mem) :=
  let service name sg := (L.model name sg vs m).map fun (v, m', _) => (v, m')
  let builtin name sg := match lookup_builtin_function name sg with
    | some f => (builtin_function_sem f vs).map (·, m)
    | none => service name sg
  match ef with
  | .EF_external name sg => service name sg
  | .EF_builtin name sg | .EF_runtime name sg => builtin name sg
  | .EF_malloc => result (Cexec.do_ef_malloc idle vs m)
  | .EF_free => result (Cexec.do_ef_free idle vs m)
  | .EF_memcpy size align => result (Cexec.do_ef_memcpy size align idle vs m)
  | .EF_annot .. | .EF_debug .. => some (.Vundef, m)
  | .EF_annot_val .. => match vs with
    | [v] => some (v, m)
    | _ => none
  | .EF_vload .. | .EF_vstore .. | .EF_inline_asm .. => none

omit [ABI] in
theorem alloc_size (sz : Ptrofs) : Cexec.do_alloc_size (Vptrofs sz) = some sz := by
  simp [Cexec.do_alloc_size, LCC.Archi.ptr64, Vptrofs, POfs.of_int64_eq, POfs.to_int64_eq]

theorem answer_only {L : Objects.Library} {ef : ExternalFunction} {ge : Senv.T} {vs : List Val} {m m' : Mem} {t : Trace}
    {v : Val} {r : Val × Mem} (call : @external_call L.calls ef ge vs m t v m') (h : answer L ef vs m = some r) :
    r = (v, m') := by
  letI := L.calls
  have service : ∀ {name sg}, L.sem name sg ge vs m t v m' →
      (L.model name sg vs m).map (fun (v, m', _) => (v, m')) = some r → r = (v, m') := by
    rintro name sg ⟨X, model, -⟩ h
    rw [model] at h
    cases h
    rfl
  have builtin : ∀ {name sg}, builtin_or_external_sem name sg ge vs m t v m' →
      (match lookup_builtin_function name sg with
        | some f => (builtin_function_sem f vs).map (·, m)
        | none => (L.model name sg vs m).map fun (v, m', _) => (v, m')) = some r → r = (v, m') := by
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
      simp only [builtin_or_external_sem, hf] at h call
      exact service call h
  cases ef with
  | EF_external name sg => exact service call h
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

omit [ABI] in
/-- The stack that the unit needs with library `L`, with the part for library
    functions, if it ends in `fuel` steps. -/
def need (L : Objects.Library) (fuel : Nat) (o : Pipeline.Options) (s : Pipeline.Source) : Option Int := do
  let linear ← (Pipeline.withOracles o s Compiler.lower).toOption
  match Stacking.transf_program (abi := ⟨o.abi⟩) linear with
  | .ok mach =>
    let peak ← letI : ABI := ⟨o.abi⟩; Expand.stackPeak o.abi (Pipeline.symbols o s) (answer L) fuel mach
    return peak + Expanded.libraryStack
  | .error _ => none

omit [ABI] in
theorem need_fits {L : Objects.Library} {fuel : Nat} {o : Pipeline.Options} {s : Pipeline.Source} {N b : Int}
    (h : need L fuel o s = some b) (le : b ≤ N) :
    letI : ABI := ⟨o.abi⟩; letI := L.calls; Pipeline.FitsStack o s N := by
  letI : ABI := ⟨o.abi⟩
  letI := L.calls
  intro linear hl mach hm
  simp only [need, hl, Except.toOption, bind, Option.bind] at h
  rw [hm] at h
  dsimp only at h
  split at h <;> cases h
  rename_i peak hp
  exact (Expand.stackPeak_fits answer_only hp (by omega)).2

end LCC.AArch64.Integration.Stack
