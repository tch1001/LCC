/- Executable silent transitions for internal ARM Linear states.
   External calls and builtins are outside the evaluator. -/
import LCC.ARM.LinearSemantics

namespace LCC.ARM.Linear

def start (cfg : Config) (p : Program) : Option State :=
  let ge := Genv.globalenv p
  match Genv.init_mem cfg p, ge.symbols p.prog_main with
  | some m, some b =>
    match ge.find_funct_ptr b with
    | some f =>
      if funsig f = signature_main then some (.Callstate [] f (Locmap.init .Vundef) m)
      else none
    | none => none
  | _, _ => none

def result (cfg : Config) : State → Option Int32
  | .Returnstate [] rs _ =>
    match Locmap.getpair (map_rpair Loc.R (loc_result cfg signature_main)) rs with
    | .Vint n => some n
    | _ => none
  | _ => none

def advance (cfg : Config) (ge : genv) : State → Option State
  | .Callstate s (.Internal f) rs m =>
    let (m', b) := Mem.alloc m 0 f.fn_stacksize
    some (.State s f (.Vptr b I32.zero) f.fn_code
      (LTL.undef_regs destroyed_at_function_entry (LTL.call_regs rs)) m')
  | .Returnstate (.Stackframe f sp _ c :: s) rs m => some (.State s f sp c rs m)
  | .State s f sp (i :: c) rs m =>
    match i with
    | .Lgetstack sl ofs ty dst =>
      some (.State s f sp c (Locmap.set (.R dst) (rs (.S sl ofs ty))
        (LTL.undef_regs (LTL.destroyed_by_getstack sl) rs)) m)
    | .Lsetstack src sl ofs ty =>
      some (.State s f sp c (Locmap.set (.S sl ofs ty) (rs (.R src))
        (LTL.undef_regs (destroyed_by_setstack ty) rs)) m)
    | .Lop op args dst =>
      match eval_operation cfg ge.symbols sp op (LTL.reglist rs args) (Mem.valid_pointer m) with
      | some v => some (.State s f sp c (Locmap.set (.R dst) v
          (LTL.undef_regs (destroyed_by_op cfg op) rs)) m)
      | none => none
    | .Lload chunk addr args dst =>
      match eval_addressing sp addr (LTL.reglist rs args) with
      | some a =>
        match Memory.loadv cfg chunk m a with
        | some v => some (.State s f sp c (Locmap.set (.R dst) v
            (LTL.undef_regs (destroyed_by_load chunk addr) rs)) m)
        | none => none
      | none => none
    | .Lstore chunk addr args src =>
      match eval_addressing sp addr (LTL.reglist rs args) with
      | some a =>
        match Memory.storev cfg chunk m a (rs (.R src)) with
        | some m' => some (.State s f sp c
            (LTL.undef_regs (destroyed_by_store chunk addr) rs) m')
        | none => none
      | none => none
    | .Lcall sg ros =>
      match find_function ge ros rs with
      | some fd =>
        if sg = funsig fd then some (.Callstate (.Stackframe f sp rs c :: s) fd rs m)
        else none
      | none => none
    | .Ltailcall sg ros =>
      let rs' := LTL.return_regs (parent_locset s) rs
      match sp, find_function ge ros rs' with
      | .Vptr b ofs, some fd =>
        if ofs = I32.zero ∧ sg = funsig fd then
          match Mem.free m b 0 f.fn_stacksize with
          | some m' => some (.Callstate s fd rs' m')
          | none => none
        else none
      | _, _ => none
    | .Lbuiltin .. => none
    | .Llabel _ => some (.State s f sp c rs m)
    | .Lgoto l =>
      match find_label l f.fn_code with
      | some c' => some (.State s f sp c' rs m)
      | none => none
    | .Lcond cond args l =>
      let rs' := LTL.undef_regs (destroyed_by_cond cond) rs
      match eval_condition cond (LTL.reglist rs args) (Mem.valid_pointer m) with
      | some true =>
        match find_label l f.fn_code with
        | some c' => some (.State s f sp c' rs' m)
        | none => none
      | some false => some (.State s f sp c rs' m)
      | none => none
    | .Ljumptable arg table =>
      match rs (.R arg) with
      | .Vint n =>
        match table[n.toNat]? with
        | some l =>
          match find_label l f.fn_code with
          | some c' => some (.State s f sp c' (LTL.undef_regs destroyed_by_jumptable rs) m)
          | none => none
        | none => none
      | _ => none
    | .Lreturn =>
      match sp with
      | .Vptr b ofs =>
        if ofs = I32.zero then
          match Mem.free m b 0 f.fn_stacksize with
          | some m' => some (.Returnstate s (LTL.return_regs (parent_locset s) rs) m')
          | none => none
        else none
      | _ => none
  | _ => none

theorem start_iff {cfg : Config} {p : Program} {s : State} : start cfg p = some s ↔ InitialState cfg p s := by
  constructor
  · intro h
    unfold start at h
    dsimp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact .initial_state_intro _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
  · intro h
    cases h with
    | initial_state_intro b f m hmem hs hf hsig => simp [start, hmem, hs, hf, hsig]

theorem result_iff {cfg : Config} {s : State} {n : Int32} : result cfg s = some n ↔ FinalState cfg s n := by
  constructor
  · intro h
    unfold result at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact .final_state_intro _ _ _ (by assumption)
  · intro h
    cases h with
    | final_state_intro rs m r hr =>
      simp only [result, hr]

variable {cfg : Config} {ext : ExternalCall}

theorem advance_sound {ge : genv} {s s' : State} (h : advance cfg ge s = some s') :
    Step cfg ext ge s [] s' := by
  cases s with
  | State s f sp c rs m =>
    cases c with
    | nil => contradiction
    | cons i c =>
      cases i <;> simp only [advance] at h
      case Lgetstack => cases h; exact .exec_Lgetstack _ _ _ _ _ _ _ _ _ _ _ rfl
      case Lsetstack => cases h; exact .exec_Lsetstack _ _ _ _ _ _ _ _ _ _ _ rfl
      case Lop =>
        split at h <;> try contradiction
        cases h
        exact .exec_Lop _ _ _ _ _ _ _ _ _ _ _ (by assumption) rfl
      case Lload =>
        split at h <;> try contradiction
        split at h <;> try contradiction
        cases h
        exact .exec_Lload _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption) (by assumption) rfl
      case Lstore =>
        split at h <;> try contradiction
        split at h <;> try contradiction
        cases h
        exact .exec_Lstore _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption) (by assumption) rfl
      case Lcall =>
        split at h <;> try contradiction
        split at h <;> try contradiction
        cases h
        exact .exec_Lcall _ _ _ _ _ _ _ _ _ (by assumption) (by assumption)
      case Ltailcall =>
        split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i good
        rcases good with ⟨rfl, rfl⟩
        split at h <;> try contradiction
        cases h
        exact .exec_Ltailcall _ _ _ _ _ _ _ _ _ _ _ rfl (by assumption) rfl (by assumption)
      case Lbuiltin => contradiction
      case Llabel => cases h; exact .exec_Llabel _ _ _ _ _ _ _
      case Lgoto =>
        split at h <;> try contradiction
        cases h
        exact .exec_Lgoto _ _ _ _ _ _ _ _ (by assumption)
      case Lcond =>
        split at h <;> try contradiction
        · split at h <;> try contradiction
          cases h
          exact .exec_Lcond_true _ _ _ _ _ _ _ _ _ _ _ (by assumption) rfl (by assumption)
        · cases h
          exact .exec_Lcond_false _ _ _ _ _ _ _ _ _ _ (by assumption) rfl
      case Ljumptable =>
        split at h <;> try contradiction
        split at h <;> try contradiction
        split at h <;> try contradiction
        cases h
        exact .exec_Ljumptable _ _ _ _ _ _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption) rfl
      case Lreturn =>
        split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i good
        subst good
        split at h <;> try contradiction
        cases h
        exact .exec_Lreturn _ _ _ _ _ _ _ (by assumption)
  | Callstate s fd rs m =>
    cases fd with
    | External => contradiction
    | Internal f =>
      cases hm : Mem.alloc m 0 f.fn_stacksize
      simp only [advance, hm] at h
      cases h
      exact .exec_function_internal _ _ _ _ _ _ _ hm rfl
  | Returnstate s rs m =>
    cases s with
    | nil => contradiction
    | cons frame s =>
      cases frame
      simp only [advance] at h
      cases h
      exact .exec_return _ _ _ _ _ _ _

theorem advance_unique {ge : genv} {s s' other : State} {t : Trace}
    (h : advance cfg ge s = some s') (otherStep : Step cfg ext ge s t other) :
    t = [] ∧ other = s' := by
  cases otherStep
  case exec_Ltailcall s f b sg ros c rs m rs' fd m' hrs hf hs hm =>
    subst rs'
    exact ⟨rfl, by simpa [advance, hf, hs, hm] using h⟩
  all_goals first
    | contradiction
    | (constructor; rfl; apply Option.some.inj; simpa [advance, *] using h)

end LCC.ARM.Linear
