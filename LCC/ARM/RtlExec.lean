/- Evaluation of internal RTL programs. External calls and builtins are
   outside the evaluator. -/
import LCC.ARM.ExpandedRtl
import LCC.ARM.Evaluator

namespace LCC.ARM.ExpandedRtl

open LCC.Smallstep
open Upper (Conf)
open Upper.RTL

variable [Conf]

def start (p : Program) : Option State := do
  let m ← Upper.Genv.init_mem p
  let b ← Upper.Genv.find_symbol (Upper.Genv.globalenv p) p.prog_main
  let f ← Upper.Genv.find_funct_ptr (Upper.Genv.globalenv p) b
  if funsig f = signature_main then some (.Callstate [] f [] m) else none

def result : State → Option Int32
  | .Returnstate [] (.Vint n) _ => some n
  | _ => none

instance (v : Val) (x : Xtype) : Decidable (Upper.Val.has_argtype v x) := by
  cases x <;> cases v <;> unfold Upper.Val.has_argtype <;> infer_instance

def argtypes : List Val → List Xtype → Bool
  | [], [] => true
  | v :: vs, x :: xs => decide (Upper.Val.has_argtype v x) && argtypes vs xs
  | _, _ => false

theorem argtypes_iff {vs : List Val} {xs : List Xtype} :
    argtypes vs xs = true ↔ Upper.Val.has_argtype_list vs xs := by
  constructor
  · intro h
    induction vs generalizing xs with
    | nil => cases xs with
      | nil => exact .nil
      | cons => contradiction
    | cons v vs ih => cases xs with
      | nil => contradiction
      | cons x xs =>
        simp only [argtypes, Bool.and_eq_true, decide_eq_true_eq] at h
        exact .cons h.1 (ih h.2)
  · intro h
    induction h with
    | nil => rfl
    | cons h _ ih => simp only [argtypes, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h, ih⟩

def advance (ge : genv) : State → Option State
  | .Callstate s (.Internal f) args m =>
    let (m', b) := Upper.Mem.alloc m 0 f.fn_stacksize
    if argtypes args f.fn_sig.sig_args then
      some (.State s f (.Vptr b Upper.POfs.zero) f.fn_entrypoint (init_regs args f.fn_params) m')
    else none
  | .Returnstate (.Stackframe res f sp pc rs :: s) v m => some (.State s f sp pc (rs # res <- v) m)
  | .State s f sp pc rs m =>
    match PTree.get pc f.fn_code with
    | some (.Inop pc') => some (.State s f sp pc' rs m)
    | some (.Iop op args res pc') => do
      let v ← Upper.eval_operation ge sp op (rs ## args) m
      some (.State s f sp pc' (rs # res <- v) m)
    | some (.Iload chunk addr args dst pc') => do
      let a ← Upper.eval_addressing ge sp addr (rs ## args)
      let v ← Upper.Mem.loadv chunk m a
      some (.State s f sp pc' (rs # dst <- v) m)
    | some (.Istore chunk addr args src pc') => do
      let a ← Upper.eval_addressing ge sp addr (rs ## args)
      let m' ← Upper.Mem.storev chunk m a (rs # src)
      some (.State s f sp pc' rs m')
    | some (.Icall sg ros args res pc') => do
      let fd ← find_function ge ros rs
      if funsig fd = sg then some (.Callstate (.Stackframe res f sp pc' rs :: s) fd (rs ## args) m) else none
    | some (.Itailcall sg ros args) =>
      match sp with
      | .Vptr stk ofs => do
        let fd ← find_function ge ros rs
        if ofs = Upper.POfs.zero ∧ funsig fd = sg then
          (Upper.Mem.free m stk 0 f.fn_stacksize).map (.Callstate s fd (rs ## args))
        else none
      | _ => none
    | some (.Icond cond args ifso ifnot) => do
      let b ← Upper.eval_condition cond (rs ## args) m
      some (.State s f sp (if b then ifso else ifnot) rs m)
    | some (.Ijumptable arg table) =>
      match rs # arg with
      | .Vint n => (list_nth_z table (I32.unsigned n)).map fun pc' => .State s f sp pc' rs m
      | _ => none
    | some (.Ireturn r) =>
      match sp with
      | .Vptr stk ofs =>
        if ofs = Upper.POfs.zero then
          (Upper.Mem.free m stk 0 f.fn_stacksize).map (.Returnstate s (regmap_optget r .Vundef rs))
        else none
      | _ => none
    | _ => none
  | _ => none

variable [Upper.ExternalCalls] {ge : genv} {s s' : State}

theorem advance_sound (h : advance ge s = some s') : Step ge s [] s' := by
  unfold advance at h
  split at h
  · dsimp only at h
    split at h <;> try contradiction
    next ok => cases h; exact .exec_function_internal _ _ _ _ _ _ (argtypes_iff.mp ok) rfl
  · cases h; exact .exec_return ..
  · split at h
    · next hc => cases h; exact .exec_Inop _ _ _ _ _ _ _ hc
    · next hc =>
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact .exec_Iop _ _ _ _ _ _ _ _ _ _ _ hc hv
    · next hc =>
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact .exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _ hc ha hv
    · next hc =>
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨m', hm, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact .exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _ hc ha hm
    · next hc =>
      obtain ⟨fd, hf, h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> try contradiction
      next e => cases h; exact .exec_Icall _ _ _ _ _ _ _ _ _ _ _ _ hc hf e
    · next hc =>
      split at h <;> try contradiction
      obtain ⟨fd, hf, hk⟩ := Option.bind_eq_some_iff.mp h
      clear h
      split at hk <;> try contradiction
      next e =>
      obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨rfl, e⟩ := e
      exact .exec_Itailcall _ _ _ _ _ _ _ _ _ _ _ hc hf e hm
    · next hc =>
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact .exec_Icond _ _ _ _ _ _ _ _ _ _ _ _ hc hb rfl
    · next hc =>
      split at h <;> try contradiction
      next ha =>
      obtain ⟨pc, hn, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .exec_Ijumptable _ _ _ _ _ _ _ _ _ _ hc ha hn
    · next hc =>
      split at h <;> try contradiction
      split at h <;> try contradiction
      next e =>
      subst e
      obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .exec_Ireturn _ _ _ _ _ _ _ _ hc hm
    · contradiction
  · contradiction

theorem advance_unique {t : Trace} {other : State} (h : advance ge s = some s')
    (st : Step ge s t other) : t = [] ∧ other = s' := by
  cases st with
  | exec_Ibuiltin => simp [advance, *] at h
  | exec_function_external => simp [advance] at h
  | exec_function_internal s f args m m' stk ok al =>
    simp only [advance, al, argtypes_iff.mpr ok, if_true] at h
    exact ⟨rfl, Option.some.inj h⟩
  | exec_return => exact ⟨rfl, Option.some.inj h⟩
  | _ => exact ⟨rfl, Option.some.inj (by simpa [advance, *] using h)⟩

def machine (p : Program) : Machine State := ⟨start p, result, advance (Upper.Genv.globalenv p)⟩

theorem evaluates (p : Program) : Evaluates (semantics p) (machine p) where
  start_iff := by
    intro s
    constructor
    · intro h
      obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> try contradiction
      next sig => cases h; exact .initial_state_intro _ _ _ hm hb hf sig
    · rintro ⟨b, f, m, hm, hs, hf, sig⟩
      simp [machine, start, hm, hs, hf, sig]
      rfl
  result_iff := by
    intro s n
    constructor
    · intro h
      simp only [machine] at h
      unfold result at h
      split at h <;> try contradiction
      cases h
      exact .final_state_intro _ _
    · rintro ⟨⟩
      rfl
  sound h := ⟨[], advance_sound h, rfl⟩
  unique := by
    rintro s s' _ other h ⟨t, st, rfl⟩
    obtain ⟨rfl, rfl⟩ := advance_unique h st
    exact ⟨rfl, rfl⟩
  not_final := by
    rintro s _ s' ⟨t, st, rfl⟩
    cases st <;> rfl

omit [Upper.ExternalCalls] in
def run (p : Program) (fuel : Nat) : Option Int32 := (machine p).run fuel

theorem run_correct {p : Program} {fuel : Nat} {n : Int32} (ok : run p fuel = some n) (b : ProgramBehavior) :
    ProgramBehaves (semantics p) b ↔ b = .Terminates E0 n := (evaluates p).run_correct ok b

end LCC.ARM.ExpandedRtl
