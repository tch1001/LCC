/-
  The two semantics of typed units as one: without new objects
  (`Objects.eval` and so on) and with them (`Objects.Temp.eval`). The
  equations have the choice as a parameter, so that a proof about the source
  serves both.
-/
import LCC.Cparser.ObjectFlat
import LCC.Cparser.ObjectTempStmt

namespace LCC.Cparser.CSemantics.Mode
open Objects
open Scalars (Target select holds holdsList)

/-! ## Expressions -/

def eval : Bool → Ctx → Mem → C.exp → Option (Out Item)
  | true => Temp.eval
  | false => Objects.eval

def evalArgs : Bool → Ctx → Mem → List C.exp → List Ctypes.type → Option (Out (List Val))
  | true => Temp.evalArgs
  | false => Objects.evalArgs

/-- The type of the object that a call makes. -/
def result (τ : Bool) (t : Ctypes.type) : Option Ctypes.type := if τ then Temp.result t else none

variable {τ : Bool} {Γ : Ctx} {m : Mem}

theorem eval_const {c t} : eval τ Γ m (.mk (.EConst c) t) = Objects.eval Γ m (.mk (.EConst c) t) := by
  cases τ
  · rfl
  · rw [eval, Temp.eval]

theorem eval_sizeof {t u} : eval τ Γ m (.mk (.ESizeof t) u) = Objects.eval Γ m (.mk (.ESizeof t) u) := by
  cases τ
  · rfl
  · rw [eval, Temp.eval]

theorem eval_alignof {t u} :
    eval τ Γ m (.mk (.EAlignof t) u) = Objects.eval Γ m (.mk (.EAlignof t) u) := by
  cases τ
  · rfl
  · rw [eval, Temp.eval]

theorem eval_var {id t} : eval τ Γ m (.mk (.EVar id) t) = Objects.eval Γ m (.mk (.EVar id) t) := by
  cases τ
  · rfl
  · rw [eval, Temp.eval]

theorem eval_unop {op e t} : eval τ Γ m (.mk (.EUnop op e) t) = (do
    evalUnary Γ.names.toComposites op (← Γ.type e) (eval τ Γ m e)) := by
  cases τ
  · rw [eval, Objects.eval]
  · rw [eval, Temp.eval]

theorem eval_binop {op a b u t} : eval τ Γ m (.mk (.EBinop op a b u) t) = (do
    evalBinary Γ.names.toComposites op (← Γ.type a) (← Γ.type b) (Γ.names.type u) (eval τ Γ m a)
      fun m => eval τ Γ m b) := by
  cases τ
  · rw [eval, Objects.eval]
  · rw [eval, Temp.eval]

theorem eval_conditional {c a b u} : eval τ Γ m (.mk (.EConditional c a b) u) = (do
    evalConditional Γ.names.toComposites (← Γ.type c) (← Γ.type a) (← Γ.type b)
      (← Γ.names.type u) (eval τ Γ m c) (fun m => eval τ Γ m a) fun m => eval τ Γ m b) := by
  cases τ
  · rw [eval, Objects.eval]
  · rw [eval, Temp.eval]

theorem eval_cast {t e u} : eval τ Γ m (.mk (.ECast t e) u) = (do
    let (v, m, X) ← converted Γ.names.toComposites (← Γ.type e) (← Γ.names.type t) (eval τ Γ m e)
    return (.value v, m, X)) := by
  cases τ
  · rw [eval, Objects.eval]
  · rw [eval, Temp.eval]

theorem eval_compound {t i u} : eval τ Γ m (.mk (.ECompound t i) u) = (do
    guard τ
    let n := Γ.names.size (← Γ.names.type t)
    let (m, b) := Mem.alloc m 0 n
    let (_, m, X) ← Temp.initial Γ (Temp.Ctx.only Γ b n) m (.mk (.EVar Temp.origin) t) i
    return (.place b POfs.zero, m, Temp.mark b :: settle X)) := by
  cases τ
  · rw [eval, Objects.eval] <;> intros <;> first | rfl | contradiction
  · rw [eval, Temp.eval]; rfl

theorem eval_call {f args u} : eval τ Γ m (.mk (.ECall f args) u) = (do
    let t ← Γ.type f
    match result τ t with
    | some s =>
        guard (Γ.names.type u == some s)
        Temp.content Γ.names.toComposites s
          (Temp.fill Γ.names.toComposites Γ.call t s (eval τ Γ m f) fun m ts => evalArgs τ Γ m args ts)
    | none =>
        let us ← Γ.further t args
        evalCall Γ.names.toComposites Γ.call t (eval τ Γ m f)
          fun m ts => evalArgs τ Γ m args (ts ++ us)) := by
  cases τ
  · rw [eval, Objects.eval]; rfl
  · rw [eval, Temp.eval]; rfl

theorem evalArgs_nil {ts} : evalArgs τ Γ m [] ts = if ts.isEmpty then some ([], m, []) else none := by
  cases τ <;> cases ts
  all_goals first | rw [evalArgs, Objects.evalArgs] | rw [evalArgs, Temp.evalArgs]
  all_goals first | rfl | (intros; contradiction)

theorem evalArgs_none {a as} : evalArgs τ Γ m (a :: as) [] = none := by
  cases τ
  · rw [evalArgs, Objects.evalArgs] <;> intros <;> contradiction
  · rw [evalArgs, Temp.evalArgs] <;> intros <;> contradiction

theorem evalArgs_cons {a as t ts} : evalArgs τ Γ m (a :: as) (t :: ts) = (do
    evalMore (converted Γ.names.toComposites (← Γ.type a) t (eval τ Γ m a))
      fun m => evalArgs τ Γ m as ts) := by
  cases τ
  · rw [evalArgs, Objects.evalArgs]; rfl
  · rw [evalArgs, Temp.evalArgs]; rfl

/-! ## Values and clauses -/

def value (τ : Bool) (Γ : Ctx) (m : Mem) (e : C.exp) : Option (Out Val) := do
  load Γ.names.toComposites (← Γ.type e) (eval τ Γ m e)

def valueAt (τ : Bool) (Γ : Ctx) (t : Ctypes.type) (m : Mem) (e : C.exp) : Option (Out Val) := do
  converted Γ.names.toComposites (← Γ.type e) t (eval τ Γ m e)

def test (τ : Bool) (Γ : Ctx) (m : Mem) (e : C.exp) : Option (Out Bool) := do
  let t ← Γ.type e
  let (v, m, X) ← rvalue Γ.names.toComposites t (eval τ Γ m e)
  return (← Cop.bool_val v t m, m, X)

theorem value_false : value false = Objects.value := rfl
theorem value_true : value true = Temp.value := rfl
theorem valueAt_false : valueAt false = Objects.valueAt := rfl
theorem valueAt_true : valueAt true = Temp.valueAt := rfl
theorem test_false : test false = Objects.test := rfl
theorem test_true : test true = Temp.test := rfl

def perform (τ : Bool) (Γ : Ctx) : List C.exp → Mem → Option (Out Unit)
  | [], m => some ((), m, [])
  | e :: es, m => do
      let (_, m, X) ← value τ Γ m e
      after X (perform τ Γ es m)

theorem perform_false (es : List C.exp) (m : Mem) : perform false Γ es m = Objects.perform Γ es m := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih => simp only [perform, Objects.perform, ih, value_false]

theorem perform_true (es : List C.exp) (m : Mem) : perform true Γ es m = Temp.perform Γ es m := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih => simp only [perform, Temp.perform, ih, value_true]

def declare (τ : Bool) (Γ : Ctx) (m : Mem) : C.decl → Option (Out Unit)
  | .mk s id _ none => do
      guard (automatic s)
      let (b, n) ← Γ.slots.lookup id.stamp
      return ((), Mem.renew m b n, [])
  | .mk s id ty (some i) => do
      guard (automatic s)
      perform τ Γ (← steps Γ.names true (.mk (.EVar id) ty) i) m

theorem declare_false (d : C.decl) : declare false Γ m d = Objects.declare Γ m d := by
  obtain ⟨s, id, ty, _ | i⟩ := d
  · rfl
  · simp only [declare, Objects.declare, perform_false]

theorem declare_true (d : C.decl) : declare true Γ m d = Temp.declare Γ m d := by
  obtain ⟨s, id, ty, _ | i⟩ := d
  · rfl
  · simp only [declare, Temp.declare, perform_true]

def action (τ : Bool) (Γ : Ctx) (m : Mem) : C.stmt → Option (Out Unit)
  | .mk .Sskip _ => some ((), m, [])
  | .mk (.Sdo e) _ => perform τ Γ [e] m
  | _ => none

theorem action_false (s : C.stmt) : action false Γ m s = Objects.action Γ m s := by
  unfold action Objects.action
  split <;> simp only [perform_false]

theorem action_true (s : C.stmt) : action true Γ m s = Temp.action Γ m s := by
  unfold action Temp.action
  split <;> simp only [perform_true]

/-! ## Statements -/

def confine {α} (τ : Bool) (r : Option (Out α)) : Option (Out α) := if τ then Temp.confine r else r

def enclose (τ : Bool) (r : Option (Out Flow)) : Option (Out Flow) := if τ then Temp.enclose r else r

def run : Bool → Ctx → Ctypes.type → Nat → Mem → C.stmt → Option (Out Flow)
  | true => Temp.run
  | false => Objects.run

def runList : Bool → Ctx → Ctypes.type → Nat → Mem → List C.stmt → Option (Out Flow)
  | true => Temp.runList
  | false => Objects.runList

def resume : Bool → Ctx → Ctypes.type → Nat → Target → Mem → C.stmt → Option (Out Flow)
  | true => Temp.resume
  | false => Objects.resume

def resumeList : Bool → Ctx → Ctypes.type → Nat → Target → Mem → List C.stmt → Option (Out Flow)
  | true => Temp.resumeList
  | false => Objects.resumeList

/-- The loop with the ends of the new objects. -/
def cycle (τ : Bool) (Γ : Ctx) (R : Ctypes.type) (n : Nat) (a : C.exp) (b : C.stmt)
    (next : Mem → Option (Out Unit)) : Nat → Mem → Option (Out Flow) :=
  loop (fun m => confine τ (test τ Γ m a)) (fun m => enclose τ (run τ Γ R n m b)) next

variable {R : Ctypes.type} {n : Nat} {u : Target} {l : C.location}

theorem run_skip : run τ Γ R n m (.mk .Sskip l) = some (.normal, m, []) := by
  cases τ
  · rw [run, Objects.run]
  · rw [run, Temp.run]

theorem run_do {e} : run τ Γ R n m (.mk (.Sdo e) l) = (do
    let (_, m, X) ← value τ Γ m e
    return (.normal, m, X)) := by
  cases τ
  · rw [run, Objects.run]; rfl
  · rw [run, Temp.run]; rfl

theorem run_decl {d} : run τ Γ R n m (.mk (.Sdecl d) l) = (do
    let (_, m, X) ← declare τ Γ m d
    return (.normal, m, X)) := by
  cases τ
  · rw [run, Objects.run, declare_false]
  · rw [run, Temp.run, declare_true]

theorem run_return {e} : run τ Γ R n m (.mk (.Sreturn (some e)) l) = (do
    let (v, m, X) ← valueAt τ Γ R m e
    return (.returned v, m, X)) := by
  cases τ
  · rw [run, Objects.run]; rfl
  · rw [run, Temp.run]; rfl

theorem run_leave : run τ Γ R n m (.mk (.Sreturn none) l) = (do
    guard (R == .Tvoid)
    return (.returned .Vundef, m, [])) := by
  cases τ
  · rw [run, Objects.run]
  · rw [run, Temp.run]

theorem run_break : run τ Γ R n m (.mk .Sbreak l) = some (.broken, m, []) := by
  cases τ
  · rw [run, Objects.run]
  · rw [run, Temp.run]

theorem run_continue : run τ Γ R n m (.mk .Scontinue l) = some (.continued, m, []) := by
  cases τ
  · rw [run, Objects.run]
  · rw [run, Temp.run]

theorem run_goto {x} : run τ Γ R n m (.mk (.Sgoto x) l) = some (.jumped x, m, []) := by
  cases τ
  · rw [run, Objects.run]
  · rw [run, Temp.run]

theorem run_labeled {x s} : run τ Γ R n m (.mk (.Slabeled x s) l) = run τ Γ R n m s := by
  cases τ
  · rw [run, Objects.run]
  · rw [run, Temp.run]

theorem run_seq {s t} : run τ Γ R n m (.mk (.Sseq s t) l) = (do
    andThen (← run τ Γ R n m s) (fun m => run τ Γ R n m t)) := by
  cases τ
  · rw [run, Objects.run]
  · rw [run, Temp.run]

theorem run_if {a s t} : run τ Γ R n m (.mk (.Sif a s t) l) = (do
    let (b, m, X) ← test τ Γ m a
    after X (if b then run τ Γ R n m s else run τ Γ R n m t)) := by
  cases τ
  · rw [run, Objects.run]; rfl
  · rw [run, Temp.run]; rfl

theorem run_while {a b} : run τ Γ R n m (.mk (.Swhile a b) l) =
    cycle τ Γ R n a b (fun m => some ((), m, [])) n m := by
  cases τ
  · rw [run, Objects.run]; rfl
  · rw [run, Temp.run]; rfl

theorem run_doWhile {a b} : run τ Γ R n m (.mk (.Sdowhile b a) l) = (do
    again (← enclose τ (run τ Γ R n m b)) (cycle τ Γ R n a b (fun m => some ((), m, [])) n)) := by
  cases τ
  · rw [run, Objects.run]; rfl
  · rw [run, Temp.run]; rfl

theorem run_for {i a j b} : run τ Γ R n m (.mk (.Sfor i a j b) l) = (do
    let (_, m, X) ← action τ Γ m i
    after X (cycle τ Γ R n a b (fun m => confine τ (action τ Γ m j)) n m)) := by
  cases τ
  · rw [run, Objects.run]; simp only [action_false]; rfl
  · rw [run, Temp.run]; simp only [action_true]; rfl

theorem run_switch {e b} : run τ Γ R n m (.mk (.Sswitch e b) l) = (do
    let (v, m, X) ← value τ Γ m e
    let (wide, z) ← selector v (← Γ.type e)
    match select wide z b with
    | none => return (.normal, m, X)
    | some t => after X (switched <$> resume τ Γ R n t m b)) := by
  cases τ
  · rw [run, Objects.run]; rfl
  · rw [run, Temp.run]; rfl

theorem run_block {ss} : run τ Γ R n m (.mk (.Sblock ss) l) = (do
    let bs ← (locals ss).mapM fun d => Γ.slots.lookup d.1.stamp
    leave (bs.map (·.1)) ss (← runList τ Γ R n (enter bs m) ss)) := by
  cases τ
  · rw [run, Objects.run]; rfl
  · rw [run, Temp.run]; rfl

theorem runList_nil : runList τ Γ R n m [] = some (.normal, m, []) := by
  cases τ
  · rw [runList, Objects.runList]
  · rw [runList, Temp.runList]

theorem runList_cons {s ss} : runList τ Γ R n m (s :: ss) = (do
    andThen (← run τ Γ R n m s) (fun m => runList τ Γ R n m ss)) := by
  cases τ
  · rw [runList, Objects.runList]; rfl
  · rw [runList, Temp.runList]; rfl

theorem resume_labeled {x s} : resume τ Γ R n u m (.mk (.Slabeled x s) l) =
    if u.hits x then run τ Γ R n m s else resume τ Γ R n u m s := by
  cases τ
  · rw [resume, Objects.resume]; rfl
  · rw [resume, Temp.resume]; rfl

theorem resume_seq {a b} : resume τ Γ R n u m (.mk (.Sseq a b) l) =
    if holds u a then do andThen (← resume τ Γ R n u m a) (fun m => run τ Γ R n m b)
    else resume τ Γ R n u m b := by
  cases τ
  · rw [resume, Objects.resume]; rfl
  · rw [resume, Temp.resume]; rfl

theorem resume_if {e a b} : resume τ Γ R n u m (.mk (.Sif e a b) l) =
    if holds u a then resume τ Γ R n u m a else resume τ Γ R n u m b := by
  cases τ
  · rw [resume, Objects.resume]
  · rw [resume, Temp.resume]

theorem resume_while {a b} : resume τ Γ R n u m (.mk (.Swhile a b) l) = (do
    again (← enclose τ (resume τ Γ R n u m b)) (cycle τ Γ R n a b (fun m => some ((), m, [])) n)) := by
  cases τ
  · rw [resume, Objects.resume]; rfl
  · rw [resume, Temp.resume]; rfl

theorem resume_doWhile {a b} : resume τ Γ R n u m (.mk (.Sdowhile b a) l) = (do
    again (← enclose τ (resume τ Γ R n u m b)) (cycle τ Γ R n a b (fun m => some ((), m, [])) n)) := by
  cases τ
  · rw [resume, Objects.resume]; rfl
  · rw [resume, Temp.resume]; rfl

theorem resume_for {i a j b} : resume τ Γ R n u m (.mk (.Sfor i a j b) l) = (do
    again (← enclose τ (resume τ Γ R n u m b)) (fun m => do
      let (_, m, X) ← confine τ (action τ Γ m j)
      after X (cycle τ Γ R n a b (fun m => confine τ (action τ Γ m j)) n m))) := by
  cases τ
  · rw [resume, Objects.resume]; simp only [action_false]; rfl
  · rw [resume, Temp.resume]; simp only [action_true]; rfl

theorem resume_switch {e b} : resume τ Γ R n u m (.mk (.Sswitch e b) l) =
    if u.deep then switched <$> resume τ Γ R n u m b else none := by
  cases τ
  · rw [resume, Objects.resume]
  · rw [resume, Temp.resume]

theorem resume_block {ss} : resume τ Γ R n u m (.mk (.Sblock ss) l) = (do
    let bs ← (locals ss).mapM fun d => Γ.slots.lookup d.1.stamp
    leave (bs.map (·.1)) ss (← resumeList τ Γ R n u (join bs m) ss)) := by
  cases τ
  · rw [resume, Objects.resume]; rfl
  · rw [resume, Temp.resume]; rfl

/-- Statements that contain no other one have no target. -/
theorem resume_simple {d} (h : match d with
    | .Slabeled .. | .Sseq .. | .Sif .. | .Swhile .. | .Sdowhile .. | .Sfor .. | .Sswitch ..
    | .Sblock _ => False
    | _ => True) : resume τ Γ R n u m (.mk d l) = none := by
  cases τ
  · cases d <;> simp_all [resume, Objects.resume]
  · cases d <;> simp_all [resume, Temp.resume]

theorem resumeList_nil : resumeList τ Γ R n u m [] = none := by
  cases τ
  · rw [resumeList, Objects.resumeList]
  · rw [resumeList, Temp.resumeList]

theorem resumeList_cons {s ss} : resumeList τ Γ R n u m (s :: ss) =
    if holds u s then do andThen (← resume τ Γ R n u m s) (fun m => runList τ Γ R n m ss)
    else resumeList τ Γ R n u m ss := by
  cases τ
  · rw [resumeList, Objects.resumeList]; rfl
  · rw [resumeList, Temp.resumeList]; rfl

theorem resume_none {s} (h : holds u s = false) (m : Mem) : resume τ Γ R n u m s = none := by
  cases τ
  · exact Objects.resume_none (Γ := Γ) (R := R) (n := n) u s h m
  · exact Temp.resume_none (Γ := Γ) (R := R) (n := n) u s h m

/-! ## Functions -/

def runFun : Bool → Names → Layout → Oracle → Nat → C.fundef → List Val → Mem → Option (Out Val)
  | true => Temp.runFun
  | false => Objects.runFun

theorem runFun_eq {N Λ φ f vs} : runFun τ N Λ φ n f vs m = (do
    guard (header f)
    let R ← N.type f.fd_ret
    let ds ← sizes N true (frame f)
    let is ← sizes N false (nested f.fd_body)
    let (E, m₁) := allocate (ds ++ is) m
    let m₂ ← bindParams N f.fd_params E vs m₁
    let Γ : Ctx := ⟨N, Λ, φ, E⟩
    let (v, m₃, X) ← finish R (fun l m => enclose τ (resume τ Γ R n (.label l) m f.fd_body)) n
      (← enclose τ (run τ Γ R n m₂ f.fd_body))
    let m₄ ← Mem.free_list (exit ((E.drop ds.length).map (·.2.1)) m₃)
      ((E.take ds.length).map fun s => (s.2.1, 0, s.2.2))
    return (v, m₄, settle (before m.nextblock (paramReads N f.fd_params vs ++ X)))) := by
  cases τ <;> rfl

def callWith : Bool → Model → Names → Layout → (Block → Option Callee) → Nat → Oracle
  | true => Temp.callWith
  | false => Objects.callWith

theorem runFun_false : runFun false = Objects.runFun := rfl
theorem callWith_false : callWith false = Objects.callWith := rfl

theorem callWith_zero {X N Λ code} : callWith τ X N Λ code 0 = fun _ _ _ _ => none := by
  cases τ <;> rfl

theorem callWith_succ {X N Λ code b t vs} : callWith τ X N Λ code (n+1) b t vs m = (do
    match ← code b with
    | .defined f =>
        guard (funType N f == some t)
        runFun τ N Λ (callWith τ X N Λ code n) n f vs m
    | .external name u =>
        guard (N.type u == some t)
        let .Tfunction ts r cc := t | none
        X name (Ctypes.signature_of_type ts r cc) vs m) := by
  cases τ <;> rfl

end LCC.Cparser.CSemantics.Mode
