/-
  The semantics of units from Elab with structures as results of functions
  and with compound literals. Both make objects without a name:

  * A call with a structure result makes a new object for it and passes its
    address to the function. The call denotes the value of this object.
  * A compound literal makes a new object, runs its initializers there and
    denotes the object.

  The objects made in one execution of a loop body, of a controlling
  expression or of the part of a function between two jumps die at its end.
  This is earlier than in C for a literal in a controlling expression and
  for one that is still used after a jump, and later than in C for a result.

  The rest is the semantics of ObjectRun with the same operators.
  StructPassing and Unblock turn both features into ordinary objects.
-/
import LCC.Cparser.ObjectLink

namespace LCC.Cparser.CSemantics.Objects.Temp
open Scalars (Target select holds holdsList)

/-! ## Objects without a name -/

/-- The log entry for a new object is an access without bytes. -/
def mark (b : Block) : Access := .bytes .write b (-1) (-1)

/-- The objects made in a computation. -/
def made (X : Log) : List Block := X.filterMap fun
  | .bytes .write b lo hi => if lo == -1 && hi == -1 then some b else none
  | _ => none

/-- The new objects die at the end. -/
def confine {α} : Option (Out α) → Option (Out α)
  | some (a, m, X) => some (a, exit (made X) m, X)
  | none => none

/-- The same for a statement. A pointer to one of them is no result. -/
def enclose (r : Option (Out Flow)) : Option (Out Flow) := do
  let r ← r
  leave (made r.2.2) [] r

/-! ## Calls -/

/-- The type of the result, for a function that gets the address for it. -/
def result (t : Ctypes.type) : Option Ctypes.type :=
  match Cop.classify_fun t with
  | .fun_case_f (.Tpointer (.Tstruct s a) _ :: _) _ cc =>
      if cc.cc_structret then some (.Tstruct s a) else none
  | .fun_case_f (.Tpointer (.Tunion s a) _ :: _) _ cc =>
      if cc.cc_structret then some (.Tunion s a) else none
  | _ => none

/-- A call that stores its result, of the structure type `s`, in a new object. -/
def fill (K : Composites) (φ : Oracle) (t s : Ctypes.type) (f : Option (Out Item))
    (args : Mem → List Ctypes.type → Option (Out (List Val))) : Option (Out Block) := do
  let (.Vptr b o, m, X) ← load K t f | none
  guard (o == POfs.zero)
  let .fun_case_f (p :: ts) r cc := Cop.classify_fun t | none
  let (vs, m, Y) ← args m ts
  guard (apart X Y)
  let (m, c) := Mem.alloc m 0 (K.size s)
  let (_, m, Z) ← φ b (.Tfunction (p :: ts) r cc) (.Vptr c POfs.zero :: vs) m
  return (c, m, settle (X ++ Y) ++ mark c :: Z)

/-- The value of a structure is its address. The bytes are read here, not where
    the value is used. -/
def content (K : Composites) (s : Ctypes.type) (r : Option (Out Block)) : Option (Out Item) := do
  let (c, m, X) ← r
  return (.value (.Vptr c POfs.zero), m, X ++ span .read c POfs.zero (K.size s))

/-! ## Expressions -/

/-- The name of a new object while it is initialized. -/
def origin : C.ident := ⟨"", 0⟩

/-- An activation that only knows a new object. -/
def Ctx.only (Γ : Ctx) (b : Block) (n : Int) : Ctx := { Γ with slots := [(origin.stamp, b, n)] }

mutual
/-- As `Objects.eval`, with new objects. -/
def eval (Γ : Ctx) (m : Mem) : C.exp → Option (Out Item)
  | .mk (.EUnop op e) _ => do evalUnary Γ.names.toComposites op (← Γ.type e) (eval Γ m e)
  | .mk (.EBinop op a b u) _ => do
      evalBinary Γ.names.toComposites op (← Γ.type a) (← Γ.type b) (Γ.names.type u) (eval Γ m a)
        fun m => eval Γ m b
  | .mk (.EConditional c a b) u => do
      evalConditional Γ.names.toComposites (← Γ.type c) (← Γ.type a) (← Γ.type b)
        (← Γ.names.type u) (eval Γ m c) (fun m => eval Γ m a) fun m => eval Γ m b
  | .mk (.ECast t e) _ => do
      let (v, m, X) ← converted Γ.names.toComposites (← Γ.type e) (← Γ.names.type t) (eval Γ m e)
      return (.value v, m, X)
  | .mk (.ECall f args) u => do
      let t ← Γ.type f
      match result t with
      | some s =>
          guard (Γ.names.type u == some s)
          content Γ.names.toComposites s
            (fill Γ.names.toComposites Γ.call t s (eval Γ m f) fun m ts => evalArgs Γ m args ts)
      | none =>
          let us ← Γ.further t args
          evalCall Γ.names.toComposites Γ.call t (eval Γ m f) fun m ts => evalArgs Γ m args (ts ++ us)
  | .mk (.ECompound t i) _ => do
      let n := Γ.names.size (← Γ.names.type t)
      let (m, b) := Mem.alloc m 0 n
      let (_, m, X) ← initial Γ (Ctx.only Γ b n) m (.mk (.EVar origin) t) i
      return (.place b POfs.zero, m, mark b :: settle X)
  | .mk (.EConst c) t => Objects.eval Γ m (.mk (.EConst c) t)
  | .mk (.ESizeof t) u => Objects.eval Γ m (.mk (.ESizeof t) u)
  | .mk (.EAlignof t) u => Objects.eval Γ m (.mk (.EAlignof t) u)
  | .mk (.EVar id) t => Objects.eval Γ m (.mk (.EVar id) t)

def evalArgs (Γ : Ctx) (m : Mem) : List C.exp → List Ctypes.type → Option (Out (List Val))
  | [], [] => some ([], m, [])
  | a :: as, t :: ts => do
      evalMore (converted Γ.names.toComposites (← Γ.type a) t (eval Γ m a))
        fun m => evalArgs Γ m as ts
  | _, _ => none

/-- The assignments of `steps` with values from `Γ`. The part of the new object
    at `path` is found in `Γ₀`. -/
def initial (Γ Γ₀ : Ctx) (m : Mem) (path : C.exp) : C.init → Option (Out Unit)
  | .Init_single e => do
      let (_, m, X) ← evalBinary Γ.names.toComposites .Oassign (← Γ₀.type path) (← Γ.type e)
        (Γ₀.type path) (Objects.eval Γ₀ m path) fun m => eval Γ m e
      return ((), m, X)
  | .Init_array is =>
      match Γ.names.unroll path.etyp with
      | .TArray t (some n) _ => elements Γ Γ₀ m path t n.toNat 0 is
      | _ => none
  | .Init_struct _ fs => fields Γ Γ₀ m path fs
  | .Init_union _ f i => initial Γ Γ₀ m (dot path f) i

def elements (Γ Γ₀ : Ctx) (m : Mem) (path : C.exp) (t : C.typ) (n k : Nat) :
    List C.init → Option (Out Unit)
  | [] => do
      let zs ← (List.range (n - k)).mapM fun i => Γ.names.zero t (index path (k + i) t)
      perform Γ₀ zs.flatten m
  | i :: is => do
      guard (decide (k < n))
      let (_, m, X) ← initial Γ Γ₀ m (index path k t) i
      after X (elements Γ Γ₀ m path t n (k + 1) is)

def fields (Γ Γ₀ : Ctx) (m : Mem) (path : C.exp) : List (C.field × C.init) → Option (Out Unit)
  | [] => some ((), m, [])
  | (f, i) :: fs => do
      let (_, m, X) ← initial Γ Γ₀ m (dot path f) i
      after X (fields Γ Γ₀ m path fs)
end

/-- The value of an expression. -/
def value (Γ : Ctx) (m : Mem) (e : C.exp) : Option (Out Val) := do
  load Γ.names.toComposites (← Γ.type e) (eval Γ m e)

/-- An expression statement, as `Objects.discard`. -/
def discard (Γ : Ctx) (m : Mem) (e : C.exp) : Option (Out Val) := do
  let (v, m₁, X) ← value Γ m e
  return (v, m₁, if counts Γ.names e && solid m X then fuse X else X)

/-- The value of an expression converted to a type. -/
def valueAt (Γ : Ctx) (t : Ctypes.type) (m : Mem) (e : C.exp) : Option (Out Val) := do
  converted Γ.names.toComposites (← Γ.type e) t (eval Γ m e)

def test (Γ : Ctx) (m : Mem) (e : C.exp) : Option (Out Bool) := do
  let t ← Γ.type e
  let (v, m, X) ← rvalue Γ.names.toComposites t (eval Γ m e)
  return (← Cop.bool_val v t m, m, X)

/-! ## Statements -/

/-- Evaluate full expressions for their effects. -/
def perform (Γ : Ctx) : List C.exp → Mem → Option (Out Unit)
  | [], m => some ((), m, [])
  | e :: es, m => do
      let (_, m, X) ← value Γ m e
      after X (perform Γ es m)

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

def action (Γ : Ctx) (m : Mem) : C.stmt → Option (Out Unit)
  | .mk .Sskip _ => some ((), m, [])
  | .mk (.Sdo e) _ => perform Γ [e] m
  | _ => none

mutual
/-- As `Objects.run`. New objects die after each part of an iteration. -/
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
      loop (fun m => confine (test Γ m a)) (fun m => enclose (run Γ R n m b))
        (fun m => some ((), m, [])) n m
  | .mk (.Sdowhile b a) _ => do
      again (← enclose (run Γ R n m b))
        (loop (fun m => confine (test Γ m a)) (fun m => enclose (run Γ R n m b))
          (fun m => some ((), m, [])) n)
  | .mk (.Sfor i a j b) _ => do
      let (_, m, X) ← action Γ m i
      after X (loop (fun m => confine (test Γ m a)) (fun m => enclose (run Γ R n m b))
        (fun m => confine (action Γ m j)) n m)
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

/-- As `Objects.resume`. -/
def resume (Γ : Ctx) (R : Ctypes.type) (n : Nat) (t : Target) (m : Mem) :
    C.stmt → Option (Out Flow)
  | .mk (.Slabeled l s) _ => if t.hits l then run Γ R n m s else resume Γ R n t m s
  | .mk (.Sseq a b) _ =>
      if holds t a then do andThen (← resume Γ R n t m a) (fun m => run Γ R n m b)
      else resume Γ R n t m b
  | .mk (.Sif _ a b) _ =>
      if holds t a then resume Γ R n t m a else resume Γ R n t m b
  | .mk (.Swhile a b) _ | .mk (.Sdowhile b a) _ => do
      again (← enclose (resume Γ R n t m b))
        (loop (fun m => confine (test Γ m a)) (fun m => enclose (run Γ R n m b))
          (fun m => some ((), m, [])) n)
  | .mk (.Sfor _ a j b) _ => do
      again (← enclose (resume Γ R n t m b)) (fun m => do
        let (_, m, X) ← confine (action Γ m j)
        after X (loop (fun m => confine (test Γ m a)) (fun m => enclose (run Γ R n m b))
          (fun m => confine (action Γ m j)) n m))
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

/-! ## Functions and units -/

/-- As `Objects.runFun`. New objects die at each jump and at the end. -/
def runFun (N : Names) (Λ : Layout) (φ : Oracle) (n : Nat) (f : C.fundef) (vs : List Val)
    (m : Mem) : Option (Out Val) := do
  guard (header f)
  let R ← N.type f.fd_ret
  let ds ← sizes N true (frame f)
  let is ← sizes N false (nested f.fd_body)
  let (E, m₁) := allocate (ds ++ is) m
  let m₂ ← bindParams N f.fd_params E vs m₁
  let Γ : Ctx := ⟨N, Λ, φ, E⟩
  let (v, m₃, X) ← finish R (fun l m => enclose (resume Γ R n (.label l) m f.fd_body)) n
    (← enclose (run Γ R n m₂ f.fd_body))
  let m₄ ← Mem.free_list (exit ((E.drop ds.length).map (·.2.1)) m₃)
    ((E.take ds.length).map fun s => (s.2.1, 0, s.2.2))
  return (v, m₄, settle (before m.nextblock (paramReads N f.fd_params vs ++ X)))

def callWith (X : Model) (N : Names) (Λ : Layout) (code : Block → Option Callee) : Nat → Oracle
  | 0, _, _, _, _ => none
  | n+1, b, t, vs, m => do
      match ← code b with
      | .defined f =>
          guard (funType N f == some t)
          runFun N Λ (callWith X N Λ code n) n f vs m
      | .external name u =>
          guard (N.type u == some t)
          let .Tfunction ts r cc := t | none
          X name (Ctypes.signature_of_type ts r cc) vs m

def runLinkedMain (X : Model) (n : Nat) (I : Linked) (f : C.fundef) : Option (Int32 × Trace) := do
  let (.Vint r, _, L) ← runFun I.names I.layout (callWith X I.names I.layout I.code n) n f [] I.mem
    | none
  return (r, events L)

end LCC.Cparser.CSemantics.Objects.Temp
