/-
  Statements, functions and units over objects in memory. A statement
  gives the way it ends, the memory and its accesses. The structure and
  the budget are those of ScalarSemantics.
-/
import LCC.Cparser.ObjectSemantics

namespace LCC.Cparser.CSemantics.Objects
open Scalars (Target select holds holdsList)

/-! ## Initializers -/

mutual
/-- An initializer as assignments to the parts of an object, in order. With
    `fill`, the elements of an array without an initializer become zero. An
    object with static storage is zero before its initialization. -/
def steps (N : Names) (fill : Bool) (path : C.exp) : C.init → Option (List C.exp)
  | .Init_single e => some [gets path e]
  | .Init_array is =>
      match N.unroll path.etyp with
      | .TArray t (some n) _ => elements N fill path t n.toNat 0 is
      | .TArray _ none _ => if is.isEmpty then some [] else none
      | _ => none
  | .Init_struct _ fs => fields N fill path fs
  | .Init_union _ f i => steps N fill (dot path f) i

def elements (N : Names) (fill : Bool) (path : C.exp) (t : C.typ) (n k : Nat) :
    List C.init → Option (List C.exp)
  | [] =>
      if fill then do
        return (← (List.range (n - k)).mapM fun i => N.zero t (index path (k + i) t)).flatten
      else some []
  | i :: is => do
      guard (decide (k < n))
      return (← steps N fill (index path k t) i) ++ (← elements N fill path t n (k + 1) is)

def fields (N : Names) (fill : Bool) (path : C.exp) :
    List (C.field × C.init) → Option (List C.exp)
  | [] => some []
  | (f, i) :: fs => do return (← steps N fill (dot path f) i) ++ (← fields N fill path fs)
end

/-! ## Control -/

/-- How a statement ends. A jump looks for its label further out. -/
inductive Flow where
  | normal
  | broken
  | continued
  | returned (v : Val)
  | jumped (l : String)

/-- Count the accesses made before. -/
def after {α} (X : Log) (r : Option (Out α)) : Option (Out α) := do
  let (a, m, Y) ← r
  return (a, m, X ++ Y)

/-- Go on after a normal end. -/
def andThen (r : Out Flow) (k : Mem → Option (Out Flow)) : Option (Out Flow) :=
  match r with
  | (.normal, m, X) => after X (k m)
  | r => some r

/-- Go on after one execution of a loop body. -/
def again (r : Out Flow) (k : Mem → Option (Out Flow)) : Option (Out Flow) :=
  match r with
  | (.normal, m, X) | (.continued, m, X) => after X (k m)
  | (.broken, m, X) => some (.normal, m, X)
  | r => some r

/-- A break in a switch body ends the switch. -/
def switched : Out Flow → Out Flow
  | (.broken, m, X) => (.normal, m, X)
  | r => r

/-- The loop `for (; head; next) body`. -/
def loop (head : Mem → Option (Out Bool)) (body : Mem → Option (Out Flow))
    (next : Mem → Option (Out Unit)) : Nat → Mem → Option (Out Flow)
  | 0, _ => none
  | n+1, m => do
      let (b, m, X) ← head m
      if b then
        after X (do
          again (← body m) fun m => do
            let (_, m, Y) ← next m
            after Y (loop head body next n m))
      else return (.normal, m, X)

/-! ## Local objects -/

/-- The objects declared directly in a block. -/
def locals : List C.stmt → List (C.ident × C.typ)
  | [] => []
  | .mk (.Sdecl d) _ :: ss => (d.id, d.ty) :: locals ss
  | _ :: ss => locals ss

mutual
/-- The objects declared in all blocks of a body, in textual order. -/
def nested : C.stmt → List (C.ident × C.typ)
  | .mk (.Sdecl d) _ => [(d.id, d.ty)]
  | .mk (.Sseq a b) _ | .mk (.Sif _ a b) _ => nested a ++ nested b
  | .mk (.Swhile _ b) _ | .mk (.Sdowhile b _) _ | .mk (.Sfor _ _ _ b) _
  | .mk (.Sswitch _ b) _ | .mk (.Slabeled _ b) _ => nested b
  | .mk (.Sblock ss) _ => nestedList ss
  | _ => []

def nestedList : List C.stmt → List (C.ident × C.typ)
  | [] => []
  | s :: ss => nested s ++ nestedList ss
end

/-- Start the lifetimes of the objects of a block. -/
def enter (bs : List (Block × Int)) (m : Mem) : Mem := bs.foldl (fun m p => Mem.renew m p.1 p.2) m

/-- Objects that are already alive keep their contents. This happens for a
    jump to a label in the block from the same block. -/
def join (bs : List (Block × Int)) (m : Mem) : Mem :=
  bs.foldl (fun m p => if Mem.valid_pointer m p.1 0 then m else Mem.renew m p.1 p.2) m

def exit (bs : List Block) (m : Mem) : Mem := bs.foldl Mem.retire m

/-- The lifetimes of the objects of a block end with its execution, and a
    pointer to one of them is no result. A jump to a label in the same
    block does not leave it. -/
def leave (bs : List Block) (ss : List C.stmt) : Out Flow → Option (Out Flow)
  | (.jumped l, m, X) =>
      some (.jumped l, if holdsList (.label l) ss then m else exit bs m, X)
  | (.returned (.Vptr b o), m, X) =>
      if b ∈ bs then none else some (.returned (.Vptr b o), exit bs m, X)
  | (o, m, X) => some (o, exit bs m, X)

/-- Evaluate full expressions for their effects. -/
def perform (Γ : Ctx) : List C.exp → Mem → Option (Out Unit)
  | [], m => some ((), m, [])
  | e :: es, m => do
      let (_, m, X) ← value Γ m e
      after X (perform Γ es m)

/-- The declaration of an object of a block. Elab moves static ones out. -/
def automatic (s : C.storage) : Bool :=
  s == .Storage_auto || s == .Storage_register || s == .Storage_default

/-- Without an initializer the object becomes indeterminate each time the
    declaration is reached. The assignments of an initializer are no counting
    statements (`counts`), so they are the same as expression statements. -/
def declare (Γ : Ctx) (m : Mem) : C.decl → Option (Out Unit)
  | .mk s id _ none => do
      guard (automatic s)
      let (b, n) ← Γ.slots.lookup id.stamp
      return ((), Mem.renew m b n, [])
  | .mk s id ty (some i) => do
      guard (automatic s)
      let es ← steps Γ.names true (.mk (.EVar id) ty) i
      guard (es.all fun e => !counts Γ.names e)
      perform Γ es m

/-- The clauses of a for loop are skips or expression statements. -/
def action (Γ : Ctx) (m : Mem) : C.stmt → Option (Out Unit)
  | .mk .Sskip _ => some ((), m, [])
  | .mk (.Sdo e) _ => perform Γ [e] m
  | _ => none

def selector (v : Val) (t : Ctypes.type) : Option (Bool × Int) := do
  return (Cop.classify_switch t == .switch_case_l, ← Cop.sem_switch_arg v t)

/-! ## Statements -/

mutual
/-- Statements of one activation with the result type `R`. -/
def run (Γ : Ctx) (R : Ctypes.type) (n : Nat) (m : Mem) : C.stmt → Option (Out Flow)
  | .mk .Sskip _ => some (.normal, m, [])
  | .mk (.Sdo e) _ => do
      let (_, m, X) ← discard Γ m e
      return (.normal, m, X)
  | .mk (.Sdecl d) _ => do
      let (_, m, X) ← declare Γ m d
      return (.normal, m, X)
  | .mk (.Sreturn (some e)) _ => do
      let (v, m, X) ← valueAt Γ R m e
      return (.returned v, m, X)
  | .mk (.Sreturn none) _ => do
      guard (R == .Tvoid)
      return (.returned .Vundef, m, [])
  | .mk .Sbreak _ => some (.broken, m, [])
  | .mk .Scontinue _ => some (.continued, m, [])
  | .mk (.Sgoto l) _ => some (.jumped l, m, [])
  | .mk (.Slabeled _ s) _ => run Γ R n m s
  | .mk (.Sseq s t) _ => do andThen (← run Γ R n m s) (fun m => run Γ R n m t)
  | .mk (.Sif a s t) _ => do
      let (b, m, X) ← test Γ m a
      after X (if b then run Γ R n m s else run Γ R n m t)
  | .mk (.Swhile a b) _ =>
      loop (test Γ · a) (fun m => run Γ R n m b) (fun m => some ((), m, [])) n m
  | .mk (.Sdowhile b a) _ => do
      again (← run Γ R n m b)
        (loop (test Γ · a) (fun m => run Γ R n m b) (fun m => some ((), m, [])) n)
  | .mk (.Sfor i a j b) _ => do
      let (_, m, X) ← action Γ m i
      after X (loop (test Γ · a) (fun m => run Γ R n m b) (action Γ · j) n m)
  | .mk (.Sswitch e b) _ => do
      let (v, m, X) ← value Γ m e
      let (wide, z) ← selector v (← Γ.type e)
      match select wide z b with
      | none => return (.normal, m, X)
      | some t => after X (switched <$> resume Γ R n t m b)
  | .mk (.Sblock ss) _ => do
      let bs ← (locals ss).mapM fun d => Γ.slots.lookup d.1.stamp
      leave (bs.map (·.1)) ss (← runList Γ R n (enter bs m) ss)
  | _ => none

def runList (Γ : Ctx) (R : Ctypes.type) (n : Nat) (m : Mem) : List C.stmt → Option (Out Flow)
  | [] => some (.normal, m, [])
  | s :: ss => do andThen (← run Γ R n m s) (fun m => runList Γ R n m ss)

/-- Execution of a statement from a target inside it. -/
def resume (Γ : Ctx) (R : Ctypes.type) (n : Nat) (t : Target) (m : Mem) :
    C.stmt → Option (Out Flow)
  | .mk (.Slabeled l s) _ => if t.hits l then run Γ R n m s else resume Γ R n t m s
  | .mk (.Sseq a b) _ =>
      if holds t a then do andThen (← resume Γ R n t m a) (fun m => run Γ R n m b)
      else resume Γ R n t m b
  | .mk (.Sif _ a b) _ =>
      if holds t a then resume Γ R n t m a else resume Γ R n t m b
  | .mk (.Swhile a b) _ | .mk (.Sdowhile b a) _ => do
      again (← resume Γ R n t m b)
        (loop (test Γ · a) (fun m => run Γ R n m b) (fun m => some ((), m, [])) n)
  | .mk (.Sfor _ a j b) _ => do
      again (← resume Γ R n t m b) (fun m => do
        let (_, m, X) ← action Γ m j
        after X (loop (test Γ · a) (fun m => run Γ R n m b) (action Γ · j) n m))
  | .mk (.Sswitch _ b) _ =>
      if t.deep then switched <$> resume Γ R n t m b else none
  | .mk (.Sblock ss) _ => do
      let bs ← (locals ss).mapM fun d => Γ.slots.lookup d.1.stamp
      leave (bs.map (·.1)) ss (← resumeList Γ R n t (join bs m) ss)
  | _ => none

def resumeList (Γ : Ctx) (R : Ctypes.type) (n : Nat) (t : Target) (m : Mem) :
    List C.stmt → Option (Out Flow)
  | [] => none
  | s :: ss =>
      if holds t s then do andThen (← resume Γ R n t m s) (fun m => runList Γ R n m ss)
      else resumeList Γ R n t m ss
end

/-! ## Functions -/

/-- A function without variable arguments. A call of an inline function uses the
    definition in the unit, as in CompCert, also if the function is not static. -/
def header (f : C.fundef) : Bool :=
  (match f.fd_storage with
    | .Storage_default | .Storage_extern | .Storage_static => true
    | _ => false) && f.fd_attrib.all hint && !f.fd_vararg

/-- The type of a function, as its callers see it. -/
def funType (N : Names) (f : C.fundef) : Option Ctypes.type :=
  N.type (.TFun f.fd_ret (some f.fd_params) false (f.fd_attrib.filter structured))

/-- Parameters and header locals live as long as the activation. -/
def frame (f : C.fundef) : List (C.ident × C.typ) :=
  f.fd_params ++ f.fd_locals.map fun d => (d.id, d.ty)

/-- The stamps and sizes of objects, and whether they are alive at entry. -/
def sizes (N : Names) (live : Bool) (ps : List (C.ident × C.typ)) :
    Option (List (Nat × Int × Bool)) :=
  ps.mapM fun p => do return (p.1.stamp, N.size (← N.type p.2), live)

/-- One block for each object, without a size if it is not alive. -/
def allocate : List (Nat × Int × Bool) → Mem → List (Nat × Block × Int) × Mem
  | [], m => ([], m)
  | (i, n, live) :: ds, m =>
      let r := Mem.alloc m 0 (if live then n else 0)
      let s := allocate ds r.1
      ((i, r.2, n) :: s.1, s.2)

/-- Parameters are initialized objects, and their number must match. -/
def bindParams (N : Names) : List (C.ident × C.typ) → List (Nat × Block × Int) → List Val →
    Mem → Option Mem
  | [], _, [], m => some m
  | (_, t) :: ps, (_, b, _) :: E, v :: vs, m => do
      let (_, m, _) ← assign N.toComposites (← N.type t) b POfs.zero v m
      bindParams N ps E vs m
  | _, _, _, _ => none

/-- The bytes that a structure parameter is copied from. -/
def copied (K : Composites) (t : Ctypes.type) (v : Val) : Log :=
  match Ctypes.access_mode t, v with
  | .By_copy, .Vptr b o => span .read b o (K.size t)
  | _, _ => []

/-- What the caller sees of the initialization of the parameters. -/
def paramReads (N : Names) : List (C.ident × C.typ) → List Val → Log
  | (_, t) :: ps, v :: vs =>
      (match N.type t with
        | some t => copied N.toComposites t v
        | none => []) ++ paramReads N ps vs
  | _, _ => []

/-- Follow the jumps of an activation. A void function may fall off its
    end. For main, Elab has already appended `return 0`. -/
def finish (R : Ctypes.type) (enter : String → Mem → Option (Out Flow)) :
    Nat → Out Flow → Option (Out Val)
  | _, (.returned v, m, X) => some (v, m, X)
  | _, (.normal, m, X) => if R == .Tvoid then some (.Vundef, m, X) else none
  | n+1, (.jumped l, m, X) => do after X (finish R enter n (← enter l m))
  | _, _ => none

/-- An activation. The objects of inner blocks have no size until their
    block is entered, and they are gone at the end. The caller sees the
    accesses to objects it could know. -/
def runFun (N : Names) (Λ : Layout) (φ : Oracle) (n : Nat) (f : C.fundef) (vs : List Val)
    (m : Mem) : Option (Out Val) := do
  guard (header f)
  let R ← N.type f.fd_ret
  let ds ← sizes N true (frame f)
  let is ← sizes N false (nested f.fd_body)
  let (E, m₁) := allocate (ds ++ is) m
  let m₂ ← bindParams N f.fd_params E vs m₁
  let Γ : Ctx := ⟨N, Λ, φ, E⟩
  let (v, m₃, X) ← finish R (fun l m => resume Γ R n (.label l) m f.fd_body) n
    (← run Γ R n m₂ f.fd_body)
  let m₄ ← Mem.free_list (exit ((E.drop ds.length).map (·.2.1)) m₃)
    ((E.take ds.length).map fun s => (s.2.1, 0, s.2.2))
  return (v, m₄, settle (before m.nextblock (paramReads N f.fd_params vs ++ X)))

/-- One unit of budget is spent on entering a function. The caller's type
    must be that of the definition. -/
def call (N : Names) (Λ : Layout) (code : Block → Option C.fundef) : Nat → Oracle
  | 0, _, _, _, _ => none
  | n+1, b, t, vs, m => do
      let f ← code b
      guard (funType N f == some t)
      runFun N Λ (call N Λ code n) n f vs m

end LCC.Cparser.CSemantics.Objects
