/- Executable silent transitions of AArch64 RTL. External calls and builtins
   are outside the evaluator. A successful run determines the behavior of the
   program, hence that of the assembly generated from it. -/
import LCC.AArch64.RTL
import LCC.Target.Evaluator

namespace LCC.AArch64.RTL
open Smallstep Target

def start (p : program) : Option State := do
  let ge := Genv.globalenv p
  let m ← Genv.init_mem p
  let b ← Genv.find_symbol ge p.prog_main
  let f ← Genv.find_funct_ptr ge b
  if funsig f = signature_main then some (.Callstate [] f [] m) else none

def result : State → Option Int32
  | .Returnstate [] (.Vint n) _ => some n
  | _ => none

/-- The stack pointer of a function that frees its stack block. -/
private def block : Val → Option Block
  | .Vptr b ofs => if ofs = POfs.zero then some b else none
  | _ => none

def advance (ge : genv) : State → Option State
  | .Callstate s (.Internal f) args m =>
    if Val.has_argtype_list args f.fn_sig.sig_args then
      let (m', b) := Mem.alloc m 0 f.fn_stacksize
      some (.State s f (.Vptr b POfs.zero) f.fn_entrypoint (init_regs args f.fn_params) m')
    else none
  | .Returnstate (.Stackframe res f sp pc rs :: s) v m =>
    some (.State s f sp pc (rs # res <- v) m)
  | .State s f sp pc rs m => do
    match ← PTree.get pc f.fn_code with
    | .Inop pc' => some (.State s f sp pc' rs m)
    | .Iop op args res pc' =>
      let v ← eval_operation ge sp op (rs ## args) m
      some (.State s f sp pc' (rs # res <- v) m)
    | .Iload chunk addr args dst pc' =>
      let a ← eval_addressing ge sp addr (rs ## args)
      let v ← Mem.loadv chunk m a
      some (.State s f sp pc' (rs # dst <- v) m)
    | .Istore chunk addr args src pc' =>
      let a ← eval_addressing ge sp addr (rs ## args)
      let m' ← Mem.storev chunk m a (rs # src)
      some (.State s f sp pc' rs m')
    | .Icall sig ros args res pc' =>
      let fd ← find_function ge ros rs
      if funsig fd = sig then
        some (.Callstate (.Stackframe res f sp pc' rs :: s) fd (rs ## args) m)
      else none
    | .Itailcall sig ros args =>
      let b ← block sp
      let fd ← find_function ge ros rs
      let m' ← Mem.free m b 0 f.fn_stacksize
      if funsig fd = sig then some (.Callstate s fd (rs ## args) m') else none
    | .Ibuiltin .. => none
    | .Icond cond args ifso ifnot =>
      let b ← eval_condition cond (rs ## args) m
      some (.State s f sp (if b then ifso else ifnot) rs m)
    | .Ijumptable arg table =>
      match rs # arg with
      | .Vint n =>
        let pc' ← list_nth_z table (I32.unsigned n)
        some (.State s f sp pc' rs m)
      | _ => none
    | .Ireturn res =>
      let b ← block sp
      let m' ← Mem.free m b 0 f.fn_stacksize
      some (.Returnstate s (regmap_optget res .Vundef rs) m')
  | _ => none

def evaluator (p : program) : Evaluator State := ⟨start p, result, advance (Genv.globalenv p)⟩

private theorem block_iff {v : Val} {b : Block} : block v = some b ↔ v = .Vptr b POfs.zero := by
  cases v <;> simp [block]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem start_iff {p : program} {s : State} : start p = some s ↔ InitialState p s := by
  simp only [start, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨m, hm, b, hb, f, hf, h⟩
    split at h <;> cases h
    exact .initial_state_intro _ _ _ hm hb hf (by assumption)
  · rintro ⟨b, f, m, hm, hb, hf, hs⟩
    exact ⟨m, hm, b, hb, f, hf, if_pos hs⟩

theorem result_iff {s : State} {n : Int32} : result s = some n ↔ FinalState s n := by
  constructor
  · intro h
    unfold result at h
    split at h <;> cases h
    exact .final_state_intro _ _
  · rintro ⟨_, _⟩
    rfl

variable [ExternalCalls]

theorem advance_sound {ge : genv} {s s' : State} (h : advance ge s = some s') :
    Step ge s E0 s' := by
  cases s with
  | State s f sp pc rs m =>
    simp only [advance, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, hc, h⟩ := h
    cases i <;> simp only [Option.bind_eq_some_iff, block_iff] at h
    case Inop => cases h; exact .exec_Inop _ _ _ _ _ _ _ hc
    case Iop =>
      obtain ⟨v, hv, h⟩ := h
      cases h
      exact .exec_Iop _ _ _ _ _ _ _ _ _ _ _ hc hv
    case Iload =>
      obtain ⟨a, ha, v, hv, h⟩ := h
      cases h
      exact .exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _ hc ha hv
    case Istore =>
      obtain ⟨a, ha, m', hm, h⟩ := h
      cases h
      exact .exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _ hc ha hm
    case Icall =>
      obtain ⟨fd, hf, h⟩ := h
      split at h <;> cases h
      exact .exec_Icall _ _ _ _ _ _ _ _ _ _ _ _ hc hf (by assumption)
    case Itailcall =>
      obtain ⟨b, rfl, fd, hf, m', hm, h⟩ := h
      split at h <;> cases h
      exact .exec_Itailcall _ _ _ _ _ _ _ _ _ _ _ hc hf (by assumption) hm
    case Ibuiltin => contradiction
    case Icond =>
      obtain ⟨b, hb, h⟩ := h
      cases h
      exact .exec_Icond _ _ _ _ _ _ _ _ _ _ _ _ hc hb rfl
    case Ijumptable =>
      split at h <;> try contradiction
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨pc', hn, h⟩ := h
      cases h
      exact .exec_Ijumptable _ _ _ _ _ _ _ _ _ _ hc (by assumption) hn
    case Ireturn =>
      obtain ⟨b, rfl, m', hm, h⟩ := h
      cases h
      exact .exec_Ireturn _ _ _ _ _ _ _ _ hc hm
  | Callstate s fd args m =>
    cases fd with
    | External => contradiction
    | Internal f =>
      simp only [advance] at h
      split at h <;> cases h
      exact .exec_function_internal _ _ _ _ _ _ (by assumption) rfl
  | Returnstate s v m =>
    cases s with
    | nil => contradiction
    | cons frame s =>
      cases frame
      cases h
      exact .exec_return _ _ _ _ _ _ _ _

theorem advance_unique {ge : genv} {s s' other : State} {t : Trace}
    (h : advance ge s = some s') (step : Step ge s t other) : t = E0 ∧ other = s' := by
  cases step
  case exec_Icond b pc' hc hb hp =>
    subst hp
    simpa [advance, *] using h
  all_goals first
    | simp [advance, *] at h; done
    | simpa [advance, block, *] using h

theorem evaluator_valid (p : program) : Evaluator.Valid (semantics p) (evaluator p) where
  start_iff := start_iff
  result_iff := result_iff
  sound := advance_sound
  unique := advance_unique
  running h := by cases h <;> rfl

/-- Successful runs are complete descriptions of the program. -/
theorem run_correct {p : program} {fuel : Nat} {n : Int32}
    (ok : (evaluator p).run fuel = some n) (b : ProgramBehavior) :
    ProgramBehaves (semantics p) b ↔ b = .Terminates E0 n :=
  (evaluator_valid p).run_correct ok b

end LCC.AArch64.RTL
