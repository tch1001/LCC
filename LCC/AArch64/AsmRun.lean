/- Executable silent transitions of unexpanded AArch64 assembly, for
   programs that make no external call. The evaluator uses the instruction
   semantics of Asm.v and shares nothing with the evaluators of the source
   languages. -/
import LCC.AArch64.AsmStep
import LCC.Target.Evaluator

namespace LCC.AArch64.Asm
open Smallstep Target

def start (p : Program) : Option State :=
  (LCC.Genv.init_mem p).map fun m =>
    .State (set (set (set (fun _ => .Vundef) .PC
      (LCC.Genv.symbol_address (LCC.Genv.globalenv p) p.prog_main POfs.zero))
      (.IR .X30) Vnullptr) .SP Vnullptr) m

def result : State → Option Int32
  | .State rs _ =>
    if rs .PC = Vnullptr then
      match rs (.IR .X0) with
      | .Vint n => some n
      | _ => none
    else none

def advance (rel : Relocation) (ge : Genv) : State → Option State
  | .State rs m =>
    match rs .PC with
    | .Vptr b ofs =>
      match LCC.Genv.find_funct_ptr ge b with
      | some (.Internal f) =>
        match find_instr (POfs.unsigned ofs) f.fn_code with
        | some i =>
          match exec_instr rel ge f i rs m with
          | .Next rs' m' => some (.State rs' m')
          | .Stuck => none
        | none => none
      | _ => none
    | _ => none

def evaluator (rel : Relocation) (p : Program) : Evaluator State :=
  ⟨start p, result, advance rel (LCC.Genv.globalenv p)⟩

theorem start_iff {p : Program} {s : State} : start p = some s ↔ InitialState p s := by
  simp only [start, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact .initial_state_intro m hm
  · rintro ⟨m, hm⟩
    exact ⟨m, hm, rfl⟩

theorem result_iff {s : State} {n : Int32} : result s = some n ↔ FinalState s n := by
  constructor
  · intro h
    unfold result at h
    split at h
    split at h <;> try contradiction
    split at h <;> cases h
    exact .final_state_intro _ _ _ (by assumption) (by assumption)
  · rintro ⟨rs, m, _, hpc, hr⟩
    simp only [result, hpc, hr, if_true]

variable [ExternalCalls] {a : Archi.AbiKind} {rel : Relocation}

theorem advance_sound {ge : Genv} {s s' : State} (h : advance rel ge s = some s') :
    Step a rel ge s E0 s' := by
  unfold advance at h
  repeat' split at h <;> try contradiction
  cases h
  exact .exec_step_internal _ _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption)
    (by assumption)

theorem advance_unique {ge : Genv} {s s' other : State} {t : Trace}
    (h : advance rel ge s = some s') (step : Step a rel ge s t other) :
    t = E0 ∧ other = s' := by
  cases step with
  | exec_step_internal b ofs f i rs m rs' m' hpc hf hi hexec =>
    exact ⟨rfl, by simpa [advance, hpc, hf, hi, hexec] using h⟩
  | exec_step_builtin b ofs f ef args res rs m vargs t vres rs' m' hpc hf hi =>
    simp only [advance, hpc, hf, hi] at h
    contradiction
  | exec_step_external b ef args res rs m t rs' m' hpc hf =>
    simp [advance, hpc, hf] at h

theorem evaluator_valid (p : Program) :
    Evaluator.Valid (semantics a rel p) (evaluator rel p) where
  start_iff := start_iff
  result_iff := result_iff
  sound := advance_sound
  unique := advance_unique
  running {s t s'} h := by
    have nofinal (b ofs) {rs : Regset} {m : Mem} (hpc : rs .PC = .Vptr b ofs) :
        result (.State rs m) = none := by
      simp [result, hpc, Vnullptr, LCC.Archi.ptr64]
    change result s = none
    cases h with
    | exec_step_internal _ _ _ _ _ _ _ _ hpc => exact nofinal _ _ hpc
    | exec_step_builtin _ _ _ _ _ _ _ _ _ _ _ _ _ hpc => exact nofinal _ _ hpc
    | exec_step_external _ _ _ _ _ _ _ _ _ hpc => exact nofinal _ _ hpc

/-- Successful runs are complete descriptions of the program. -/
theorem run_correct {p : Program} {fuel : Nat} {n : Int32}
    (ok : (evaluator rel p).run fuel = some n) (b : ProgramBehavior) :
    ProgramBehaves (semantics a rel p) b ↔ b = .Terminates E0 n :=
  (evaluator_valid p).run_correct ok b

end LCC.AArch64.Asm
