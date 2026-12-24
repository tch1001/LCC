/-
  Static stack bounds for Mach programs.

  `need` assigns to each function the stack bytes that it and its callees
  use. `checkStack` accepts an assignment without trusting how it was
  computed. Recursion and calls through pointers have no such assignment.
-/
import LCC.AArch64.ExpandCorrect

namespace LCC.AArch64.Expand
open Asm Asmgen Smallstep

attribute [local instance] undefinedOrigin

variable [Caller]

/-! ## The check -/

/-- The calls in `code` fit in `total` bytes, of which the frame takes `frame`. -/
def callsFit (need : Ident → Int) (frame total : Int) (code : Mach.code) : Bool :=
  code.all fun
    | .Mcall _ (.inr id) => frame + need id ≤ total
    | .Mtailcall _ (.inr id) => need id ≤ total
    | .Mcall _ (.inl _) | .Mtailcall _ (.inl _) => false
    | _ => true

def functionFits (abi : Archi.AbiKind) (need : Ident → Int) (total : Int) (f : Mach.Function) : Bool :=
  let frame := f.fn_stacksize + extra abi f.fn_sig
  frame ≤ total && callsFit need frame total f.fn_code

def checkStack (abi : Archi.AbiKind) (p : Mach.program) (need : Ident → Int) (N : Int) : Bool :=
  let ge := LCC.Genv.globalenv p
  need p.prog_main ≤ N && (0 ≤ N : Bool) && (prog_defs_names p).all fun id => 0 ≤ need id &&
    match LCC.Genv.find_symbol ge id with
    | some b => match LCC.Genv.find_funct_ptr ge b with
      | some (.Internal f) => functionFits abi need (need id) f
      | _ => true
    | none => true

/-! ## A candidate assignment -/

/-- Frame size, callees, tail callees. -/
private def summary (abi : Archi.AbiKind) (f : Mach.Function) : Int × List Ident × List Ident :=
  (f.fn_stacksize + extra abi f.fn_sig,
    (f.fn_code.filterMap fun | .Mcall _ (.inr id) => some id | _ => none).eraseDups,
    (f.fn_code.filterMap fun | .Mtailcall _ (.inr id) => some id | _ => none).eraseDups)

private def improve (fns : List (Ident × Int × List Ident × List Ident)) (t : PTree.t Int) : PTree.t Int :=
  let need id := (PTree.get id t).getD 0
  fns.foldl (init := t) fun acc (id, frame, calls, tails) =>
    PTree.set id (tails.foldl (fun n g => max n (need g))
      (calls.foldl (fun n g => max n (frame + need g)) frame)) acc

/-- One round for each level of the call graph. -/
def stackNeed (abi : Archi.AbiKind) (p : Mach.program) : PTree.t Int :=
  let fns := p.prog_defs.filterMap fun
    | (id, .Gfun (.Internal f)) => some (id, summary abi f)
    | _ => none
  fns.foldl (fun t _ => improve fns t) (PTree.empty Int)

/-- `N` bytes of stack are enough for every execution of `p`. -/
def boundedStack (abi : Archi.AbiKind) (p : Mach.program) (N : Int) : Bool :=
  let need := stackNeed abi p
  checkStack abi p (fun id => (PTree.get id need).getD 0) N

/-! ## Correctness -/

section
variable (abi : Archi.AbiKind) (p : Mach.program) (need : Ident → Int) (N : Int)

/-- The function at `fb` and its callees fit above the frames `s`. -/
def Room (s : List Mach.Stackframe) (fb : Block) : Prop :=
  ∃ id, LCC.Genv.find_symbol (LCC.Genv.globalenv p) id = some fb ∧ stackBytes abi p s + need id ≤ N

def Callers : List Mach.Stackframe → Prop
  | [] => True
  | .Stackframe fb _ _ _ :: s => Room abi p need N s fb ∧ Callers s

def Safe : Mach.State → Prop
  | .State s fb _ _ _ _ | .Callstate s fb _ _ => Room abi p need N s fb ∧ Callers abi p need N s
  | .Returnstate s _ _ => Callers abi p need N s
end

variable {abi : Archi.AbiKind} {p : Mach.program} {need : Ident → Int} {N : Int}

omit [Caller] in
theorem check_main (h : checkStack abi p need N = true) : need p.prog_main ≤ N ∧ 0 ≤ N := by
  simp only [checkStack, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

omit [Caller] in
theorem check_function (h : checkStack abi p need N = true) {id : Ident} {b : Block}
    (sym : LCC.Genv.find_symbol (LCC.Genv.globalenv p) id = some b) :
    0 ≤ need id ∧ ∀ f, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) b = some (.Internal f) →
      frameBytes abi p b ≤ need id ∧ callsFit need (frameBytes abi p b) (need id) f.fn_code = true := by
  simp only [checkStack, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨low, fits⟩ := h.2 id (LCC.Genv.find_symbol_inversion p sym)
  refine ⟨of_decide_eq_true low, fun f fn => ?_⟩
  simp only [sym, fn, functionFits, Bool.and_eq_true, decide_eq_true_eq] at fits
  rw [frameBytes_eq fn]
  exact fits

omit [Caller] in
theorem Room.frame (check : checkStack abi p need N = true) {s : List Mach.Stackframe} {fb : Block}
    (h : Room abi p need N s fb) : frameBytes abi p fb + stackBytes abi p s ≤ N := by
  obtain ⟨id, sym, le⟩ := h
  obtain ⟨low, fits⟩ := check_function check sym
  cases fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb with
  | none => simp only [frameBytes, fn]; omega
  | some fd =>
    cases fd with
    | Internal f => have := (fits f fn).1; omega
    | External ef => simp only [frameBytes, fn]; omega

omit [Caller] in
theorem Callers.fit (check : checkStack abi p need N = true) {s : List Mach.Stackframe}
    (h : Callers abi p need N s) : stackBytes abi p s ≤ N := by
  match s with
  | [] => exact (check_main check).2
  | .Stackframe .. :: _ => exact h.1.frame check

theorem Safe.fit (check : checkStack abi p need N = true) {s : Mach.State} (h : Safe abi p need N s) :
    usage abi p s ≤ N := by
  match s with
  | .State .. => exact h.1.frame check
  | .Callstate .. | .Returnstate .. => exact Callers.fit check (by first | exact h.2 | exact h)

theorem Safe.step [ExternalCalls] {rao : Mach.Function → Mach.code → Ptrofs → Prop} {s s' : Mach.State}
    {t : Trace} (check : checkStack abi p need N = true) (wf : Mach.WfState (LCC.Genv.globalenv p) s)
    (h : Safe abi p need N s) (st : Mach.Step abi rao (LCC.Genv.globalenv p) s t s') :
    Safe abi p need N s' := by
  have member : ∀ {i : Mach.Instruction} {k c : Mach.code}, i :: k <:+ c → i ∈ c :=
    fun h => h.subset (.head _)
  cases st with
  | exec_Mcall s fb sp sig ros c ms m f f' ra find fn hra =>
    obtain ⟨⟨id, sym, le⟩, below⟩ := h
    cases wf with
    | wf_normal_state _ _ _ _ _ _ _ stack code tail =>
      cases fn.symm.trans code
      have fits := List.all_eq_true.mp ((check_function check sym).2 f fn).2 _ (member tail)
      cases ros with
      | inl => exact (Bool.false_ne_true fits).elim
      | inr g =>
        have fits := of_decide_eq_true fits
        exact ⟨⟨g, find, by simp only [stackBytes]; omega⟩, ⟨id, sym, le⟩, below⟩
  | exec_Mtailcall s fb b o sig ros c ms m f f' m' find fn =>
    obtain ⟨⟨id, sym, le⟩, below⟩ := h
    cases wf with
    | wf_normal_state _ _ _ _ _ _ _ stack code tail =>
      cases fn.symm.trans code
      have fits := List.all_eq_true.mp ((check_function check sym).2 f fn).2 _ (member tail)
      cases ros with
      | inl => exact (Bool.false_ne_true fits).elim
      | inr g =>
        have fits := of_decide_eq_true fits
        exact ⟨⟨g, find, by omega⟩, below⟩
  | exec_Mreturn | exec_function_external => exact h.2
  | _ => exact h

theorem fits_of_check [ExternalCalls] {syms : Symbols} (check : checkStack abi p need N = true) :
    Fits abi syms N p := by
  intro s₀ t s init run
  suffices ∀ {s t s'}, Star (Mach.Step abi (return_address syms abi)) (LCC.Genv.globalenv p) s t s' →
      Mach.WfState (LCC.Genv.globalenv p) s → Safe abi p need N s → Safe abi p need N s' by
    refine (this run (Mach.wf_initial p init) ?_).fit check
    cases init with
    | initial_state_intro fb m _ sym =>
      exact ⟨⟨_, sym, by have := (check_main check).1; simpa [stackBytes] using this⟩, trivial⟩
  intro s t s' run
  induction run with
  | refl => exact fun _ h => h
  | step st _ _ ih => exact fun wf h => ih (Mach.wf_step _ _ _ st wf) (h.step check wf st)

theorem boundedStack_fits [ExternalCalls] {syms : Symbols} (h : boundedStack abi p N = true) :
    Fits abi syms N p :=
  fits_of_check (need := fun id => (PTree.get id (stackNeed abi p)).getD 0) h

omit [Caller] in
theorem boundedStack_nonneg (h : boundedStack abi p N = true) : 0 ≤ N :=
  (check_main (need := fun id => (PTree.get id (stackNeed abi p)).getD 0) h).2

end LCC.AArch64.Expand
