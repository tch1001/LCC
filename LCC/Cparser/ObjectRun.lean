/-
  Statements, functions and units over objects in memory. A statement
  gives the way it ends, the memory and its accesses. The structure and
  the budget are those of ScalarSemantics.
-/
import LCC.Cparser.ObjectSemantics

namespace LCC.Cparser.CSemantics.Objects
open Scalars (Target select holds holdsList)

/-! ## Initializers -/

def number (n : Int) : C.exp := .mk (.EConst (.CInt n .IInt "")) (.TInt .IInt [])

def null : C.exp := .mk (.ECast (.TPtr (.TVoid []) []) (number 0)) (.TPtr (.TVoid []) [])

def gets (path e : C.exp) : C.exp := .mk (.EBinop .Oassign path e path.etyp) path.etyp

def index (path : C.exp) (i : Nat) (t : C.typ) : C.exp :=
  .mk (.EBinop .Oindex path (number i) (.TPtr t [])) t

def dot (path : C.exp) (f : C.field) : C.exp := .mk (.EUnop (.Odot f.fld_name) path) f.fld_typ

/-- Assignments that set an object of type `t` to zero. Structures in this
    place are not supported. -/
def zeros (N : Names) (path : C.exp) : C.typ → Option (List C.exp)
  | .TInt _ _ | .TEnum _ _ => some [gets path (number 0)]
  | .TPtr _ _ => some [gets path null]
  | .TArray t (some n) _ => do
      return (← (List.range n.toNat).mapM fun i => zeros N (index path i t) t).flatten
  | .TNamed id a =>
      match N.unroll (.TNamed id a) with
      | .TInt _ _ | .TEnum _ _ => some [gets path (number 0)]
      | .TPtr _ _ => some [gets path null]
      | _ => none
  | _ => none

mutual
/-- An initializer as assignments to the parts of an object, in order. With
    `fill`, the elements of an array without an initializer become zero. An
    object with static storage is zero before its initialization. -/
def steps (N : Names) (fill : Bool) (path : C.exp) : C.init → Option (List C.exp)
  | .Init_single e => some [gets path e]
  | .Init_array is =>
      match N.unroll path.etyp with
      | .TArray t (some n) _ => elements N fill path t n.toNat 0 is
      | _ => none
  | .Init_struct _ fs => fields N fill path fs
  | .Init_union _ f i => steps N fill (dot path f) i

def elements (N : Names) (fill : Bool) (path : C.exp) (t : C.typ) (n k : Nat) :
    List C.init → Option (List C.exp)
  | [] =>
      if fill then do
        return (← (List.range (n - k)).mapM fun i => zeros N (index path (k + i) t) t).flatten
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

/-- The block and the size of a local object. -/
def slot (Γ : Ctx) (p : C.ident × C.typ) : Option (Block × Int) := do
  return (← Γ.slots.lookup p.1.stamp, Γ.names.size (← Γ.names.type p.2))

/-- Start the lifetimes of the objects of a block. -/
def enter (bs : List (Block × Int)) (m : Mem) : Mem := bs.foldl (fun m p => Mem.renew m p.1 p.2) m

/-- Objects that are already alive keep their contents. This happens for a
    jump to a label in the block from the same block. -/
def join (bs : List (Block × Int)) (m : Mem) : Mem :=
  bs.foldl (fun m p => if Mem.valid_pointer m p.1 0 then m else Mem.renew m p.1 p.2) m

def exit (bs : List (Block × Int)) (m : Mem) : Mem := bs.foldl (fun m p => Mem.retire m p.1) m

/-- The lifetimes of the objects of a block end with its execution, and a
    pointer to one of them is no result. A jump to a label in the same
    block does not leave it. -/
def leave (bs : List (Block × Int)) (ss : List C.stmt) : Out Flow → Option (Out Flow)
  | (.jumped l, m, X) =>
      some (.jumped l, if holdsList (.label l) ss then m else exit bs m, X)
  | (.returned (.Vptr b o), m, X) =>
      if bs.any (·.1 == b) then none else some (.returned (.Vptr b o), exit bs m, X)
  | (o, m, X) => some (o, exit bs m, X)

/-- Evaluate full expressions for their effects. -/
def perform (Γ : Ctx) : List C.exp → Mem → Option (Out Unit)
  | [], m => some ((), m, [])
  | e :: es, m => do
      let (_, m, X) ← value Γ m e
      after X (perform Γ es m)

/-- Without an initializer the object becomes indeterminate each time the
    declaration is reached. -/
def declare (Γ : Ctx) (m : Mem) : C.decl → Option (Out Unit)
  | .mk .Storage_auto id ty none => do
      let (b, n) ← slot Γ (id, ty)
      return ((), Mem.renew m b n, [])
  | .mk .Storage_auto id ty (some i) => do
      perform Γ (← steps Γ.names true (.mk (.EVar id) ty) i) m
  | _ => none

/-- The clauses of a for loop are skips or expression statements. -/
def action (Γ : Ctx) (m : Mem) : C.stmt → Option (Out Unit)
  | .mk .Sskip _ => some ((), m, [])
  | .mk (.Sdo e) _ => perform Γ [e] m
  | _ => none

def selector (N : Names) (v : Val) (t : C.typ) : Option (Bool × Int) := do
  let u ← N.type t
  return (Cop.classify_switch u == .switch_case_l, ← Cop.sem_switch_arg v u)

/-! ## Statements -/

mutual
/-- Statements of one activation with the result type `R`. -/
def run (Γ : Ctx) (R : Ctypes.type) (n : Nat) (m : Mem) : C.stmt → Option (Out Flow)
  | .mk .Sskip _ => some (.normal, m, [])
  | .mk (.Sdo e) _ => do
      let (_, m, X) ← value Γ m e
      return (.normal, m, X)
  | .mk (.Sdecl d) _ => do
      let (_, m, X) ← declare Γ m d
      return (.normal, m, X)
  | .mk (.Sreturn (some e)) _ => do
      let (v, m, X) ← value Γ m e
      return (.returned (← Cop.sem_cast v (← Γ.names.type e.etyp) R m), m, X)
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
      let (wide, z) ← selector Γ.names v e.etyp
      match select wide z b with
      | none => return (.normal, m, X)
      | some t => after X (switched <$> resume Γ R n t m b)
  | .mk (.Sblock ss) _ => do
      let bs ← (locals ss).mapM (slot Γ)
      leave bs ss (← runList Γ R n (enter bs m) ss)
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
      let bs ← (locals ss).mapM (slot Γ)
      leave bs ss (← resumeList Γ R n t (join bs m) ss)
  | _ => none

def resumeList (Γ : Ctx) (R : Ctypes.type) (n : Nat) (t : Target) (m : Mem) :
    List C.stmt → Option (Out Flow)
  | [] => none
  | s :: ss =>
      if holds t s then do andThen (← resume Γ R n t m s) (fun m => runList Γ R n m ss)
      else resumeList Γ R n t m ss
end

/-! ## Functions -/

/-- A function without attributes or variable arguments. -/
def header (f : C.fundef) : Bool :=
  (f.fd_storage == .Storage_default && !f.fd_inline || f.fd_storage == .Storage_static) &&
    f.fd_attrib.isEmpty && !f.fd_vararg

/-- The type of a function, as its callers see it. -/
def funType (N : Names) (f : C.fundef) : Option Ctypes.type :=
  N.type (.TFun f.fd_ret (some f.fd_params) false [])

/-- Parameters and header locals live as long as the activation. -/
def frame (f : C.fundef) : List (C.ident × C.typ) :=
  f.fd_params ++ f.fd_locals.map fun d => (d.id, d.ty)

def sizes (N : Names) (ps : List (C.ident × C.typ)) : Option (List (Nat × Int)) :=
  ps.mapM fun p => do return (p.1.stamp, N.size (← N.type p.2))

/-- One block for each object. Those of inner blocks are not alive yet. -/
def allocate (live : Bool) : List (Nat × Int) → Mem → List (Nat × Block) × Mem
  | [], m => ([], m)
  | (i, n) :: ds, m =>
      let r := Mem.alloc m 0 (if live then n else 0)
      let s := allocate live ds r.1
      ((i, r.2) :: s.1, s.2)

/-- Parameters are initialized objects, and their number must match. -/
def bindParams (N : Names) : List (C.ident × C.typ) → List (Nat × Block) → List Val → Mem →
    Option Mem
  | [], _, [], m => some m
  | (_, t) :: ps, (_, b) :: E, v :: vs, m => do
      let (m, _) ← assign N (← N.type t) b POfs.zero v m
      bindParams N ps E vs m
  | _, _, _, _ => none

/-- Follow the jumps of an activation. A void function may fall off its
    end. For main, Elab has already appended `return 0`. -/
def finish (R : Ctypes.type) (enter : String → Mem → Option (Out Flow)) :
    Nat → Out Flow → Option (Out Val)
  | _, (.returned v, m, X) => some (v, m, X)
  | _, (.normal, m, X) => if R == .Tvoid then some (.Vundef, m, X) else none
  | n+1, (.jumped l, m, X) => do after X (finish R enter n (← enter l m))
  | _, _ => none

/-- The blocks that Csem frees when the function returns. -/
def owned (E : List (Nat × Block)) (ds : List (Nat × Int)) : List (Block × Int × Int) :=
  List.zipWith (fun p d => (p.2, 0, d.2)) E ds

/-- An activation. The caller sees the accesses to objects it could know. -/
def runFun (N : Names) (Λ : Layout) (φ : Oracle) (n : Nat) (f : C.fundef) (vs : List Val)
    (m : Mem) : Option (Out Val) := do
  guard (header f)
  let R ← N.type f.fd_ret
  let ds ← sizes N (frame f)
  let is ← sizes N (nested f.fd_body)
  let (E, m₁) := allocate true ds m
  let (E', m₂) := allocate false is m₁
  let m₃ ← bindParams N f.fd_params E vs m₂
  let Γ : Ctx := ⟨N, Λ, φ, E ++ E'⟩
  let (v, m₄, X) ← finish R (fun l m => resume Γ R n (.label l) m f.fd_body) n
    (← run Γ R n m₃ f.fd_body)
  return (v, ← Mem.free_list m₄ (owned E ds), settle (before m.nextblock X))

/-- One unit of budget is spent on entering a function. The caller's type
    must be that of the definition. -/
def call (N : Names) (Λ : Layout) (code : Block → Option C.fundef) : Nat → Oracle
  | 0, _, _, _, _ => none
  | n+1, b, t, vs, m => do
      let f ← code b
      guard (funType N f == some t)
      runFun N Λ (call N Λ code n) n f vs m

end LCC.Cparser.CSemantics.Objects
