/- Evaluation of internal LTL programs. External calls and builtins are
   outside the evaluator. -/
import LCC.ARM.LTL
import LCC.ARM.Evaluator

namespace LCC.ARM.LTL

open Smallstep

def start (cfg : Config) (p : Program) : Option State := do
  let m ← Genv.init_mem cfg p
  let b ← (Genv.globalenv p).symbols p.prog_main
  let f ← (Genv.globalenv p).find_funct_ptr b
  if funsig f = signature_main then some (.Callstate [] f (Locmap.init .Vundef) m) else none

def result (cfg : Config) : State → Option Int32
  | .Returnstate [] rs _ =>
    match Locmap.getpair (map_rpair Loc.R (loc_result cfg signature_main)) rs with
    | .Vint n => some n
    | _ => none
  | _ => none

def advance (cfg : Config) (ge : genv) : State → Option State
  | .State s f sp pc rs m => (PTree.get pc f.fn_code).map fun bb => .Block s f sp bb rs m
  | .Callstate s (.Internal f) rs m =>
    let (m',b) := Mem.alloc m 0 f.fn_stacksize
    some (.State s f (.Vptr b I32.zero) f.fn_entrypoint
      (undef_regs destroyed_at_function_entry (call_regs rs)) m')
  | .Returnstate (.Stackframe f sp _ bb :: s) rs m => some (.Block s f sp bb rs m)
  | .Block s f sp (.Lop op args res :: bb) rs m => do
    let v ← eval_operation cfg ge.symbols sp op (reglist rs args) (Mem.valid_pointer m)
    some (.Block s f sp bb (Locmap.set (.R res) v (undef_regs (destroyed_by_op cfg op) rs)) m)
  | .Block s f sp (.Lload chunk addr args dst :: bb) rs m => do
    let a ← eval_addressing sp addr (reglist rs args)
    let v ← Memory.loadv cfg chunk m a
    some (.Block s f sp bb (Locmap.set (.R dst) v (undef_regs (destroyed_by_load chunk addr) rs)) m)
  | .Block s f sp (.Lgetstack sl ofs ty dst :: bb) rs m =>
    some (.Block s f sp bb (Locmap.set (.R dst) (rs (.S sl ofs ty))
      (undef_regs (destroyed_by_getstack sl) rs)) m)
  | .Block s f sp (.Lsetstack src sl ofs ty :: bb) rs m =>
    some (.Block s f sp bb (Locmap.set (.S sl ofs ty) (rs (.R src))
      (undef_regs (destroyed_by_setstack ty) rs)) m)
  | .Block s f sp (.Lstore chunk addr args src :: bb) rs m => do
    let a ← eval_addressing sp addr (reglist rs args)
    let m' ← Memory.storev cfg chunk m a (rs (.R src))
    some (.Block s f sp bb (undef_regs (destroyed_by_store chunk addr) rs) m')
  | .Block s f sp (.Lcall sg ros :: bb) rs m => do
    let fd ← find_function ge ros rs
    if sg = funsig fd then some (.Callstate (.Stackframe f sp rs bb :: s) fd rs m) else none
  | .Block s f (.Vptr stk ofs) (.Ltailcall sg ros :: _) rs m => do
    let fd ← find_function ge ros (return_regs (parent_locset s) rs)
    if ofs = I32.zero ∧ sg = funsig fd then
      (Mem.free m stk 0 f.fn_stacksize).map (.Callstate s fd (return_regs (parent_locset s) rs))
    else none
  | .Block s f sp (.Lbranch pc :: _) rs m => some (.State s f sp pc rs m)
  | .Block s f sp (.Lcond cond args pc₁ pc₂ :: _) rs m => do
    let b ← eval_condition cond (reglist rs args) (Mem.valid_pointer m)
    some (.State s f sp (if b then pc₁ else pc₂) (undef_regs (destroyed_by_cond cond) rs) m)
  | .Block s f sp (.Ljumptable arg table :: _) rs m =>
    match rs (.R arg) with
    | .Vint n => table[n.toNat]?.map fun pc =>
        .State s f sp pc (undef_regs destroyed_by_jumptable rs) m
    | _ => none
  | .Block s f (.Vptr stk ofs) (.Lreturn :: _) rs m =>
    if ofs = I32.zero then
      (Mem.free m stk 0 f.fn_stacksize).map (.Returnstate s (return_regs (parent_locset s) rs))
    else none
  | _ => none

variable {cfg : Config} {ext : ExternalCall} {ge : genv} {s s' : State}

theorem advance_sound (h : advance cfg ge s = some s') : Step cfg ext ge s [] s' := by
  unfold advance at h
  split at h
  · obtain ⟨bb,hc,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .start_block _ _ _ _ _ _ _ hc
  · cases h; exact .function_internal _ _ _ _ _ _ rfl
  · cases h; exact .return _ _ _ _ _ _ _
  · obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact .Lop _ _ _ _ _ _ _ _ _ _ hv
  · obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact .Lload _ _ _ _ _ _ _ _ _ _ _ _ ha hv
  · cases h; exact .Lgetstack _ _ _ _ _ _ _ _ _ _
  · cases h; exact .Lsetstack _ _ _ _ _ _ _ _ _ _
  · obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m',hm,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact .Lstore _ _ _ _ _ _ _ _ _ _ _ _ ha hm
  · obtain ⟨fd,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    next e => cases h; cases e; exact .Lcall _ _ _ _ _ _ _ _ hf
  · obtain ⟨fd,hf,hk⟩ := Option.bind_eq_some_iff.mp h
    clear h
    split at hk <;> try contradiction
    next e =>
    obtain ⟨m',hm,rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨rfl,rfl⟩ := e
    exact .Ltailcall _ _ _ _ _ _ _ _ _ hf hm
  · cases h; exact .Lbranch _ _ _ _ _ _ _
  · obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact .Lcond _ _ _ _ _ _ _ _ _ _ _ hb
  · split at h <;> try contradiction
    next ha =>
    obtain ⟨pc,hn,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .Ljumptable _ _ _ _ _ _ _ _ _ _ ha hn
  · split at h <;> try contradiction
    next e =>
    subst e
    obtain ⟨m',hm,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .Lreturn _ _ _ _ _ _ _ hm
  · contradiction

theorem advance_unique {t : Trace} {other : State} (h : advance cfg ge s = some s')
    (st : Step cfg ext ge s t other) : t = [] ∧ other = s' := by
  cases st with
  | Lbuiltin => simp [advance] at h
  | function_external => simp [advance] at h
  | _ => exact ⟨rfl,Option.some.inj (by simpa [advance, *] using h)⟩

def machine (cfg : Config) (p : Program) : Machine State :=
  ⟨start cfg p,result cfg,advance cfg (Genv.globalenv p)⟩

theorem evaluates (cfg : Config) (ext : ExternalCall) (p : Program) :
    Evaluates (semantics cfg ext p) (machine cfg p) where
  start_iff := by
    intro s
    constructor
    · intro h
      obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> try contradiction
      next sig => cases h; exact .intro _ _ _ hm hb hf sig
    · rintro ⟨b,f,m,hm,hs,hf,sig⟩
      simp [machine,start,hm,hs,hf,sig]
      rfl
  result_iff := by
    intro s n
    constructor
    · intro h
      simp only [machine] at h
      unfold result at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      cases h
      exact .intro _ _ _ (by assumption)
    · rintro ⟨rs,m,_,h⟩
      simp only [machine,result,h]
  sound h := ⟨[],advance_sound h,rfl⟩
  unique := by
    rintro s s' _ other h ⟨t,st,rfl⟩
    obtain ⟨rfl,rfl⟩ := advance_unique h st
    exact ⟨rfl,rfl⟩
  not_final := by
    rintro s _ s' ⟨t,st,rfl⟩
    cases st <;> rfl

def run (cfg : Config) (p : Program) (fuel : Nat) : Option Int32 := (machine cfg p).run fuel

theorem run_correct {p : Program} {fuel : Nat} {n : Int32} (ok : run cfg p fuel = some n)
    (ext : ExternalCall) (b : ProgramBehavior) :
    ProgramBehaves (semantics cfg ext p) b ↔ b = .Terminates E0 n :=
  (evaluates cfg ext p).run_correct ok b

end LCC.ARM.LTL
