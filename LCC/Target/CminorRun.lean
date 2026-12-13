/-
  Execute one Cminor step on the shared syntax and state. External actions
  are exposed as requests with a continuation. An executable driver cannot
  silently choose an external-call semantics for an undeployed target.
-/
import LCC.Target.Cminor
import LCC.Target.Signature

namespace LCC.Target.Cminor

open LCC.Cminor

/-- Shared states carry Val, with 64-bit fields for offsets. Import only
    those values with lossless target representations. -/
def readValue (t : Target) (v : Val) : Option (Value t) :=
  let x := Value.ofVal t v
  if x.toVal = v then some x else none

theorem readValue_iff (t : Target) (v : Val) (x : Value t) :
    readValue t v = some x ↔ x.toVal = v := by
  constructor
  · unfold readValue
    dsimp
    split <;> intro h <;> cases h
    assumption
  · rintro rfl
    simp [readValue, Value.ofVal_toVal]

theorem readValue_built (v : Val) : readValue built v = some (Value.ofVal built v) := by
  exact (readValue_iff ..).mpr (Value.toVal_ofVal_built v)

def evalIn (t : Target) (ge : genv) (sp : Val) (e : env) (m : Mem) (x : Expr) : Option Val :=
  (readValue t sp).bind fun stack =>
    (eval (Genv.find_symbol ge) stack (fun i => (PTree.get i e).bind (readValue t))
      ⟨m⟩ x).map Value.toVal

theorem evalIn_built (ge : genv) (sp : Val) (e : env) (m : Mem) (x : Expr) :
    evalIn built ge sp e m x = run ge sp e m x := by
  have h : (fun i => (PTree.get i e).bind (readValue built)) =
      (fun i => (PTree.get i e).map (Value.ofVal built)) := by
    funext i
    cases PTree.get i e <;> first | rfl | exact readValue_built _
  unfold evalIn run
  rw [readValue_built, h]
  rfl

def evalList (t : Target) (ge : genv) (sp : Val) (e : env) (m : Mem) :
    List Expr → Option (List Val)
  | [] => some []
  | x :: xs => do
    let v ← evalIn t ge sp e m x
    let vs ← evalList t ge sp e m xs
    some (v :: vs)

theorem evalList_iff (ge : genv) (sp : Val) (e : env) (m : Mem)
    (xs : List Expr) (vs : List Val) :
    evalList built ge sp e m xs = some vs ↔ EvalExprList ge sp e m xs vs := by
  induction xs generalizing vs with
  | nil =>
    constructor
    · intro h; cases h; exact .eval_Enil
    · intro h; cases h; rfl
  | cons x xs ih =>
    simp only [evalList, Option.bind_eq_bind, Option.bind_eq_some_iff, evalIn_built, run_iff, ih, Option.some.injEq]
    constructor
    · rintro ⟨v, hx, vs, hxs, rfl⟩
      exact .eval_Econs hx hxs
    · intro h
      cases h with
      | eval_Econs hx hxs => exact ⟨_, hx, _, hxs, rfl⟩

def storeIn (t : Target) (m : Mem) (c : MemoryChunk) (a v : Val) : Option Mem :=
  (readValue t a).bind fun addr => (readValue t v).bind fun x =>
    (Memory.storev ⟨m⟩ c addr x).map Memory.raw

theorem storeIn_built (m : Mem) (c : MemoryChunk) (a v : Val) :
    storeIn built m c a v = Mem.storev c m a v := by
  unfold storeIn
  rw [readValue_built, readValue_built]
  change (Memory.storev ⟨m⟩ c (Value.ofVal built a) (Value.ofVal built v)).map Memory.raw = _
  simpa only [Value.toVal_ofVal_built] using
    Memory.storev_built ⟨m⟩ c (Value.ofVal built a) (Value.ofVal built v)

def argType (t : Target) (v : Val) (ty : Xtype) : Bool :=
  match ty, v with
  | .Xbool, Vint n => n == I32.zero || n == I32.one
  | .Xint8signed, Vint n => n == I32.sign_ext 8 n
  | .Xint8unsigned, Vint n => n == I32.zero_ext 8 n
  | .Xint16signed, Vint n => n == I32.sign_ext 16 n
  | .Xint16unsigned, Vint n => n == I32.zero_ext 16 n
  | .Xint, Vint _ | .Xlong, Vlong _ | .Xfloat, Vfloat _ | .Xsingle, Vsingle _ => true
  | .Xint, Vptr .. | .Xany32, Vptr .. | .Xptr, Vint _ => !t.ptr64
  | .Xlong, Vptr .. | .Xptr, Vlong _ => t.ptr64
  | .Xany32, Vint _ | .Xany32, Vsingle _ | .Xptr, Vptr .. => true
  | .Xany64, Vundef => false
  | .Xany64, _ | .Xvoid, _ => true
  | _, _ => false

def acceptArgs (t : Target) : List Val → List Xtype → Bool
  | [], [] => true
  | v :: vs, ty :: ts => (readValue t v).isSome && argType t v ty && acceptArgs t vs ts
  | _, _ => false

theorem acceptArgs_iff (vs : List Val) (ts : List Xtype) :
    acceptArgs built vs ts = true ↔ Val.has_argtype_list vs ts := by
  have ha (v : Val) (ty : Xtype) : argType built v ty = true ↔ Val.has_argtype v ty := by
    cases ty <;> cases v <;> simp [argType, Val.has_argtype, built, ptr64, Archi.ptr64]
  induction vs generalizing ts with
  | nil =>
    cases ts with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | cons => constructor <;> intro h <;> cases h
  | cons v vs ih =>
    cases ts with
    | nil => constructor <;> intro h <;> cases h
    | cons ty ts =>
      simp only [acceptArgs, readValue_built, Option.isSome_some, Bool.true_and,
        Bool.and_eq_true, ha, ih]
      constructor
      · exact fun ⟨hv, hs⟩ => .cons hv hs
      · intro h; cases h; exact ⟨by assumption, by assumption⟩

def boolValue : Val → Option Bool
  | Vint n => some (!(I32.eq n I32.zero))
  | _ => none

def switchArg : Bool → Val → Option Int
  | false, Vint n => some (I32.unsigned n)
  | true, Vlong n => some (I64.unsigned n)
  | _, _ => none

def popFrame (m : Mem) (sp : Val) (sz : Int) : Option Mem :=
  match sp with
  | Vptr b d => if d = POfs.zero then Mem.free m b 0 sz else none
  | _ => none

def lookupCall (t : Target) (ge : genv) (sg : Signature) (vf : Val) : Option fundef :=
  (Genv.find_funct ge vf).bind fun fd => if t.cminorSig fd = sg then some fd else none

/-- An external step retains the real arguments, pre-state and return
    continuation. An external call cannot be treated as an internal no-op. -/
inductive Request where
  | silent (next : State)
  | external (ef : ExternalFunction) (args : List Val) (m : Mem)
      (resume : Val → Mem → State)

def prepare (t : Target) (ge : genv) : State → Option Request
  | .State f s k sp e m =>
    let arg := evalIn t ge sp e m
    let args := evalList t ge sp e m
    match s with
    | .Sskip =>
      match k with
      | .Kseq s' k' => some (.silent (.State f s' k' sp e m))
      | .Kblock k' => some (.silent (.State f .Sskip k' sp e m))
      | .Kstop | .Kcall .. => do
        let m' ← popFrame m sp f.fn_stackspace
        some (.silent (.Returnstate Vundef k m'))
    | .Sassign id x => do
      let v ← arg x
      some (.silent (.State f .Sskip k sp (PTree.set id v e) m))
    | .Sstore c x y => do
      let a ← arg x
      let v ← arg y
      let m' ← storeIn t m c a v
      some (.silent (.State f .Sskip k sp e m'))
    | .Scall dst sg fn xs => do
      let vf ← arg fn
      let vs ← args xs
      let fd ← lookupCall t ge sg vf
      some (.silent (.Callstate fd vs (.Kcall dst f sp e k) m))
    | .Stailcall sg fn xs => do
      let vf ← arg fn
      let vs ← args xs
      let fd ← lookupCall t ge sg vf
      let m' ← popFrame m sp f.fn_stackspace
      some (.silent (.Callstate fd vs (call_cont k) m'))
    | .Sbuiltin dst ef xs => do
      let vs ← args xs
      some (.external ef vs m fun v m' => .State f .Sskip k sp (set_optvar dst v e) m')
    | .Sseq a b => some (.silent (.State f a (.Kseq b k) sp e m))
    | .Sifthenelse x a b => do
      let v ← arg x
      let c ← boolValue v
      some (.silent (.State f (if c then a else b) k sp e m))
    | .Sloop body => some (.silent (.State f body (.Kseq (.Sloop body) k) sp e m))
    | .Sblock body => some (.silent (.State f body (.Kblock k) sp e m))
    | .Sexit depth =>
      match k with
      | .Kseq _ k' => some (.silent (.State f (.Sexit depth) k' sp e m))
      | .Kblock k' =>
        match depth with
        | 0 => some (.silent (.State f .Sskip k' sp e m))
        | n + 1 => some (.silent (.State f (.Sexit n) k' sp e m))
      | _ => none
    | .Sswitch isLong x cases d => do
      let v ← arg x
      let n ← switchArg isLong v
      some (.silent (.State f (.Sexit (switch_target n d cases)) k sp e m))
    | .Sreturn none => do
      let m' ← popFrame m sp f.fn_stackspace
      some (.silent (.Returnstate Vundef (call_cont k) m'))
    | .Sreturn (some x) => do
      let v ← arg x
      let m' ← popFrame m sp f.fn_stackspace
      some (.silent (.Returnstate v (call_cont k) m'))
    | .Slabel _ body => some (.silent (.State f body k sp e m))
    | .Sgoto lbl => do
      let (body, k') ← find_label lbl f.fn_body (call_cont k)
      some (.silent (.State f body k' sp e m))
  | .Callstate (.Internal f) vs k m =>
    if acceptArgs t vs f.fn_sig.sig_args then
      let (m', b) := Mem.alloc m 0 f.fn_stackspace
      let e := set_locals f.fn_vars (set_params vs f.fn_params)
      some (.silent (.State f f.fn_body k (Vptr b POfs.zero) e m'))
    else none
  | .Callstate (.External ef) vs k m =>
    some (.external ef vs m (fun v m' => .Returnstate v k m'))
  | .Returnstate v (.Kcall dst f sp e k) m =>
    some (.silent (.State f .Sskip k sp (set_optvar dst v e) m))
  | .Returnstate .. => none

/-- The caller supplies target-specific external semantics. -/
abbrev Effects := ExternalFunction → List Val → Mem → Trace → Val → Mem → Prop

inductive Completes (effects : Effects) : Option Request → Trace → State → Prop where
  | silent (next : State) : Completes effects (some (.silent next)) E0 next
  | external {ef args m tr v m'} (resume : Val → Mem → State)
      (h : effects ef args m tr v m') :
      Completes effects (some (.external ef args m resume)) tr (resume v m')

def effectsBuilt [ExternalCalls] (ge : genv) : Effects :=
  fun ef => external_call ef (Genv.to_senv ge)

end LCC.Target.Cminor
