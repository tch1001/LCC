/-
  Source semantics of statements and functions over objects in memory.

  Every local object gets its block when the function is entered, in the
  order of the text. A block of the source starts and ends the lifetimes of
  its objects. A static local object is an object of the unit.

  No value means undefined behaviour, a form outside the fragment, or an
  exhausted budget. The budget bounds loop iterations, jumps and call
  depth, not nesting.
-/
import LCC.Cparser.ElabObjectSemantics
import LCC.Cparser.ObjectLink

namespace LCC.Cparser.ElabProof.Objects

open CSemantics.Objects (Out Log Oracle Model Flow after andThen again switched loop settle before enter join
  exit assign allocate selector load evalUnary evalBinary)
open CSemantics.Scalars (Target)

/-! ## Declarations -/

/-- What a declaration in a function makes. Only the first kind belongs to
    the activation, the others to the unit. -/
inductive Lifetime where
  | automatic
  | static
  | tag (d : Ctypes.composite_definition)
  | imported (x : String)

/-- A variable declared in a function. `scope` is that of its initializer,
    where the variable itself is already known. The definition of a structure
    and the declaration of a function `x` are also listed. -/
structure Local where
  index : Nat
  type : Ty
  quals : Quals
  life : Lifetime
  init : init_expression
  scope : Scope

def Local.static (l : Local) : Bool := match l.life with | .automatic => false | _ => true

def isBare : init_expression → Bool | .NO_INIT => true | _ => false

/-- The type that the default argument promotions give to `t`, if it is
    another one. -/
def widened : Ty → Option typeSpecifier
  | .Tint .I8 .. | .Tint .I16 .. | .Tint .IBool .. => some .Tint
  | .Tfloat .F32 _ => some .Tdouble
  | _ => none

/-- The type of a function that is declared as `t x()`, without a prototype,
    is that of the visible declaration. The default argument promotions must
    not change the types of its parameters (6.2.7, 6.7.6.3). -/
def Scope.composite (ρ : Scope) (x : String) (t : Ty) : decl_type → Option Ty
  | .PROTO_OLD .JUSTBASE [] =>
      match ρ.find x with
      | some (.object u@(.Tfunction ts _ cc) (.symbol (.file y))) =>
          if y = x ∧ resultType u = some t ∧ cc.cc_vararg = none ∧ ts.all (widened · |>.isNone) then
            some u
          else none
      | _ => none
  | _ => none

/-- The type of a declared name. An array that another place defines
    (`foreign`) can have no size. -/
def Scope.named (ρ : Scope) (foreign : Bool) (x : String) (t : Ty) (c : Quals) (d : decl_type)
    (i : init_expression) : Option (Ty × Quals) :=
  match ρ.composite x t d with
  | some u => some (u, {})
  | none => if foreign then declared ρ (some 0) t c d else initialized ρ t c d i

/-- The names of a group, which are in scope from their declarators on. A
    function or an extern object declared here is one of the unit. The value
    of a volatile object with static storage is up to the environment, so
    there is no such object here. -/
def introduceNames (s : Specifier) (ρ : Scope) : List init_name → Option (Scope × List Local)
  | [] => some (ρ, [])
  | .Init_name (.Name x d as _) i :: ns => do
      let (t, c) ← s.type ρ
      let (t, c) ← ρ.named (s.storage = .extern) x t c d i
      let t ← ρ.aligned (s.aligns ++ (← alignings as)) t
      if s.storage = .typedef || s.storage = .extern || isFunction t then
        guard (isBare i && s.storage != .static)
        let a := if s.storage = .typedef then .alias t c (ρ.values s.types) else .object t (.symbol (.file x))
        let σ := (ρ.enter x a).past 1
        let (τ, ls) ← introduceNames s σ ns
        let known := s.storage != .typedef && isFunction t
        return (τ, if known then ⟨ρ.next, t, c, .imported x, .NO_INIT, ρ⟩ :: ls else ls)
      else
        guard (Ctypes.complete_type ρ.env t)
        let static := s.storage = .static
        guard (!(static && c.volatile))
        let r := if static then .symbol (.block ρ.owner ρ.next) else .slot ρ.next
        let σ := (ρ.enter x (.object t r)).past 1
        let (τ, ls) ← introduceNames s σ ns
        return (τ, ⟨ρ.next, t, c, if static then .static else .automatic, i, σ⟩ :: ls)

/-- The variables of a declaration in a block, and the scope after it. -/
def introduce (ρ : Scope) : definition → Option (Scope × List Local)
  | .DECDEF (ss, ns) l => do
      let (σ, ds, ss') ← defineSpecifiers ρ ss
      let s ← specifier ss'
      guard (!s.inline)
      let (τ, ls) ← introduceNames s σ ns
      return ({ τ with next := ρ.next + width (.DECDEF (ss, ns) l) },
        ds.map (fun d => ⟨ρ.next, .Tvoid, {}, .tag d, .NO_INIT, ρ⟩) ++ ls)
  | .STATIC_ASSERT e .. => do guard (asserted ρ e); return (ρ, [])
  | _ => none

/-- The variables declared directly in a block. -/
def direct (ρ : Scope) : List statement → Option (List Local)
  | [] => some []
  | .DEFINITION d :: ss => do
      let (σ, ls) ← introduce ρ d
      return ls ++ (← direct σ ss)
  | s :: ss => direct (ρ.past (extent s)) ss

mutual
/-- All variables declared in a statement, in the order of the text. -/
def nested (ρ : Scope) : statement → Option (List Local)
  | .LABEL _ s _ | .CASE _ s _ | .DEFAULT s _ | .WHILE _ s _ | .DOWHILE _ s _ | .SWITCH _ s _
  | .If _ s none _ => nested ρ s
  | .If _ a (some b) _ => do return (← nested ρ a) ++ (← nested (ρ.past (extent a)) b)
  | .FOR (some (.FC_DECL d)) _ _ s _ => do
      let (σ, ls) ← introduce ρ d
      return ls ++ (← nested σ s)
  | .FOR _ _ _ s _ => nested ρ s
  | .BLOCK ss _ => nestedList ρ ss
  | _ => some []
termination_by s => sizeOf s
decreasing_by all_goals (simp_wf <;> omega)

def nestedList (ρ : Scope) : List statement → Option (List Local)
  | [] => some []
  | .DEFINITION d :: ss => do
      let (σ, ls) ← introduce ρ d
      return ls ++ (← nestedList σ ss)
  | s :: ss => do return (← nested ρ s) ++ (← nestedList (ρ.past (extent s)) ss)
termination_by ss => sizeOf ss
decreasing_by all_goals (simp_wf <;> omega)
end

/-- The variables that are local objects. -/
def automatic (ls : List Local) : List Local := ls.filter (!·.static)

/-- Their blocks and sizes. -/
def blocks (Γ : Ctx) (ls : List Local) : Option (List (Block × Int)) :=
  (automatic ls).mapM fun l => Γ.slots.lookup l.index

/-- Reaching a declaration sets the object to its initializer, or makes it
    indeterminate. -/
def start (Γ : Ctx) : List Local → Mem → Option (Out Unit)
  | [], m => some ((), m, [])
  | l :: ls, m =>
      if l.static then start Γ ls m else do
        let (b, n) ← Γ.slots.lookup l.index
        match l.init with
        | .NO_INIT => start Γ ls (Mem.renew m b n)
        | i => do
            let (_, m, X) ← assignAll Γ l.scope b (← plan l.scope Γ.env true l.type {} i) m
            after X (start Γ ls m)

/-! ## Labels -/

/-- The constant of a case label at the type of the selector. -/
def caseValue (ρ : Scope) (wide : Bool) (e : expression) : Option Int := do
  let (t, v) ← constant ρ e
  match ← Cop.sem_cast v t (if wide then .Tlong .Signed Ctypes.noattr else int) Mem.empty with
  | .Vint n => some (I32.unsigned n)
  | .Vlong n => some (I64.unsigned n)
  | _ => none

def hitsCase (t : Target) (ρ : Scope) (e : expression) : Bool :=
  match t with
  | .case w z => caseValue ρ w e == some z
  | _ => false

mutual
/-- The target lies in the statement. -/
def holds (t : Target) (ρ : Scope) : statement → Bool
  | .LABEL l s _ => t.hits (.Slabel l) || holds t ρ s
  | .CASE e s _ => hitsCase t ρ e || holds t ρ s
  | .DEFAULT s _ => t.hits .Sdefault || holds t ρ s
  | .If _ a none _ => holds t ρ a
  | .If _ a (some b) _ => holds t ρ a || holds t (ρ.past (extent a)) b
  | .FOR (some (.FC_DECL d)) _ _ b _ =>
      match introduce ρ d with
      | some (σ, _) => holds t σ b
      | none => false
  | .WHILE _ b _ | .DOWHILE _ b _ | .FOR _ _ _ b _ => holds t ρ b
  | .SWITCH _ b _ => t.deep && holds t ρ b
  | .BLOCK ss _ => holdsList t ρ ss
  | _ => false
termination_by s => sizeOf s
decreasing_by all_goals (simp_wf <;> omega)

def holdsList (t : Target) (ρ : Scope) : List statement → Bool
  | [] => false
  | .DEFINITION d :: ss =>
      match introduce ρ d with
      | some (σ, _) => holdsList t σ ss
      | none => false
  | s :: ss => holds t ρ s || holdsList t (ρ.past (extent s)) ss
termination_by ss => sizeOf ss
decreasing_by all_goals (simp_wf <;> omega)
end

/-- Where a switch body starts: at the matching case, else at default,
    else nowhere. -/
def select (wide : Bool) (z : Int) (ρ : Scope) (b : statement) : Option Target :=
  if holds (.case wide z) ρ b then some (.case wide z)
  else if holds .default ρ b then some .default else none

/-- The lifetimes of the objects of a block end with its execution, and a
    pointer to one of them is no result. A jump to a label in the same
    block does not leave it. -/
def leave (bs : List Block) (inside : String → Bool) : Out Flow → Option (Out Flow)
  | (.jumped l, m, X) => some (.jumped l, if inside l then m else exit bs m, X)
  | (.returned (.Vptr b o), m, X) =>
      if b ∈ bs then none else some (.returned (.Vptr b o), exit bs m, X)
  | (o, m, X) => some (o, exit bs m, X)

/-! ## Objects without a name

The objects that an execution of a loop body, of a controlling expression or
of a function between two jumps makes die at its end. In C the result of a
call dies earlier, after the full expression. -/

def Ctx.confine {α} (Γ : Ctx) (r : Option (Out α)) : Option (Out α) :=
  if Γ.temps then CSemantics.Objects.Temp.confine r else r

/-- The same for a statement. A pointer to one of them is no result. -/
def Ctx.enclose (Γ : Ctx) (r : Option (Out Flow)) : Option (Out Flow) :=
  if Γ.temps then do
    let r ← r
    leave (CSemantics.Objects.Temp.made r.2.2) (fun _ => false) r
  else r

/-! ## Statements -/

/-- The value of `e`, a structure of type `t`, goes to the object whose
    address the function has got. -/
def deliver (Γ : Ctx) (ρ : Scope) (t : Ty) (m : Mem) (e : expression) : Option (Out Val) := do
  load (layout Γ.env) t (evalBinary (layout Γ.env) .Oassign t (← typeOf Γ.env ρ e) none
    (evalUnary (layout Γ.env) .Oderef (.Tpointer t Ctypes.noattr)
      (do return (.place (← Γ.object (.slot 0)) POfs.zero, m, []))) fun m => eval Γ ρ m e)

def action (Γ : Ctx) (ρ : Scope) (m : Mem) : Option expression → Option (Out Unit)
  | none => some ((), m, [])
  | some e => do
      let (_, m, X) ← value Γ ρ m e
      return ((), m, X)

mutual
/-- Statements of one activation with the result type `R`. -/
def run (Γ : Ctx) (R : Ty) (n : Nat) (ρ : Scope) (m : Mem) : statement → Option (Out Flow)
  | .NOP _ => some (.normal, m, [])
  | .COMPUTATION e _ => do
      let (_, m, X) ← value Γ ρ m e
      return (.normal, m, X)
  | .RETURN (some e) _ =>
      match ρ.out with
      | none => do
          let (v, m, X) ← valueAt Γ ρ R m e
          return (.returned v, m, X)
      | some t => do
          let (_, m, X) ← deliver Γ ρ t m e
          guard (R = .Tvoid)
          return (.returned .Vundef, m, X)
  | .RETURN none _ => do
      guard (R = .Tvoid)
      return (.returned .Vundef, m, [])
  | .BREAK _ => some (.broken, m, [])
  | .CONTINUE _ => some (.continued, m, [])
  | .GOTO l _ => some (.jumped l, m, [])
  | .LABEL _ s _ | .CASE _ s _ | .DEFAULT s _ => run Γ R n ρ m s
  | .If c a none _ => do
      let (b, m, X) ← test Γ ρ m (some c)
      after X (if b then run Γ R n ρ m a else some (.normal, m, []))
  | .If c a (some e) _ => do
      let (b, m, X) ← test Γ ρ m (some c)
      after X (if b then run Γ R n ρ m a else run Γ R n (ρ.past (extent a)) m e)
  | .WHILE c b _ =>
      loop (fun m => Γ.confine (test Γ ρ m (some c))) (fun m => Γ.enclose (run Γ R n ρ m b))
        (action Γ ρ · none) n m
  | .DOWHILE c b _ => do
      again (← Γ.enclose (run Γ R n ρ m b))
        (loop (fun m => Γ.confine (test Γ ρ m (some c))) (fun m => Γ.enclose (run Γ R n ρ m b))
          (action Γ ρ · none) n)
  | .FOR none c j b _ =>
      loop (fun m => Γ.confine (test Γ ρ m c)) (fun m => Γ.enclose (run Γ R n ρ m b))
        (fun m => Γ.confine (action Γ ρ m j)) n m
  | .FOR (some (.FC_EXP e)) c j b _ => do
      let (_, m, X) ← action Γ ρ m (some e)
      after X (loop (fun m => Γ.confine (test Γ ρ m c)) (fun m => Γ.enclose (run Γ R n ρ m b))
        (fun m => Γ.confine (action Γ ρ m j)) n m)
  | .FOR (some (.FC_DECL d)) c j b _ => do
      -- The declared variables live as long as the loop.
      let (σ, ls) ← introduce ρ d
      let bs ← blocks Γ ls
      let (_, m, X) ← start Γ ls (enter bs m)
      leave (bs.map (·.1)) (fun l => holds (.label l) σ b)
        (← after X (loop (fun m => Γ.confine (test Γ σ m c)) (fun m => Γ.enclose (run Γ R n σ m b))
          (fun m => Γ.confine (action Γ σ m j)) n m))
  | .SWITCH e b _ => do
      let (v, m, X) ← value Γ ρ m e
      let (wide, z) ← selector v (← typeOf Γ.env ρ e)
      match select wide z ρ b with
      | none => return (.normal, m, X)
      | some t => after X (switched <$> resume Γ R n t ρ m b)
  | .BLOCK ss _ => do
      let bs ← blocks Γ (← direct ρ ss)
      leave (bs.map (·.1)) (fun l => holdsList (.label l) ρ ss) (← runList Γ R n ρ (enter bs m) ss)
  | _ => none
termination_by s => (sizeOf s, 0)
decreasing_by all_goals (simp_wf <;> omega)

def runList (Γ : Ctx) (R : Ty) (n : Nat) (ρ : Scope) (m : Mem) :
    List statement → Option (Out Flow)
  | [] => some (.normal, m, [])
  | .DEFINITION d :: ss => do
      let (σ, ls) ← introduce ρ d
      let (_, m, X) ← start Γ ls m
      after X (runList Γ R n σ m ss)
  | s :: ss => do
      andThen (← run Γ R n ρ m s) (fun m => runList Γ R n (ρ.past (extent s)) m ss)
termination_by ss => (sizeOf ss, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- Execution of a statement from a target inside it. -/
def resume (Γ : Ctx) (R : Ty) (n : Nat) (t : Target) (ρ : Scope) (m : Mem) :
    statement → Option (Out Flow)
  | .LABEL l s _ => if t.hits (.Slabel l) then run Γ R n ρ m s else resume Γ R n t ρ m s
  | .CASE e s _ => if hitsCase t ρ e then run Γ R n ρ m s else resume Γ R n t ρ m s
  | .DEFAULT s _ => if t.hits .Sdefault then run Γ R n ρ m s else resume Γ R n t ρ m s
  | .If _ a none _ => if holds t ρ a then resume Γ R n t ρ m a else none
  | .If _ a (some b) _ =>
      if holds t ρ a then resume Γ R n t ρ m a
      else resume Γ R n t (ρ.past (extent a)) m b
  | .WHILE c b _ | .DOWHILE c b _ => do
      again (← Γ.enclose (resume Γ R n t ρ m b))
        (loop (fun m => Γ.confine (test Γ ρ m (some c))) (fun m => Γ.enclose (run Γ R n ρ m b))
          (action Γ ρ · none) n)
  | .FOR (some (.FC_DECL d)) c j b _ => do
      let (σ, ls) ← introduce ρ d
      let bs ← blocks Γ ls
      guard (holds t σ b)
      leave (bs.map (·.1)) (fun l => holds (.label l) σ b) (← do
        again (← Γ.enclose (resume Γ R n t σ (join bs m) b)) (fun m => do
          let (_, m, X) ← Γ.confine (action Γ σ m j)
          after X (loop (fun m => Γ.confine (test Γ σ m c)) (fun m => Γ.enclose (run Γ R n σ m b))
            (fun m => Γ.confine (action Γ σ m j)) n m)))
  | .FOR _ c j b _ => do
      again (← Γ.enclose (resume Γ R n t ρ m b)) (fun m => do
        let (_, m, X) ← Γ.confine (action Γ ρ m j)
        after X (loop (fun m => Γ.confine (test Γ ρ m c)) (fun m => Γ.enclose (run Γ R n ρ m b))
          (fun m => Γ.confine (action Γ ρ m j)) n m))
  | .SWITCH _ b _ => if t.deep then switched <$> resume Γ R n t ρ m b else none
  | .BLOCK ss _ => do
      let bs ← blocks Γ (← direct ρ ss)
      leave (bs.map (·.1)) (fun l => holdsList (.label l) ρ ss) (← resumeList Γ R n t ρ (join bs m) ss)
  | _ => none
termination_by s => (sizeOf s, 0)
decreasing_by all_goals (simp_wf <;> omega)

def resumeList (Γ : Ctx) (R : Ty) (n : Nat) (t : Target) (ρ : Scope) (m : Mem) :
    List statement → Option (Out Flow)
  | [] => none
  | .DEFINITION d :: ss => do
      let (σ, _) ← introduce ρ d
      resumeList Γ R n t σ m ss
  | s :: ss =>
      if holds t ρ s then do
        andThen (← resume Γ R n t ρ m s)
          (fun m => runList Γ R n (ρ.past (extent s)) m ss)
      else resumeList Γ R n t (ρ.past (extent s)) m ss
termination_by ss => (sizeOf ss, 0)
decreasing_by all_goals (simp_wf <;> omega)
end

/-! ## Functions -/

/-- A function definition. The scope is that of the body, with the
    parameters, which are its first objects. One that returns a structure
    has the address for it as first parameter, and the result type void. -/
structure Function where
  name : String
  ret : Ty
  params : List Ty
  scope : Scope
  body : statement

def Function.type (d : Function) : Ty :=
  .Tfunction d.params d.ret { cc_default with cc_structret := d.scope.out.isSome }

/-- Parameters are initialized objects, and their number must match. -/
def bindParams (ce : Ctypes.composite_env) :
    List Ty → List (Nat × Block × Int) → List Val → Mem → Option Mem
  | [], _, [], m => some m
  | t :: ts, (_, b, _) :: E, v :: vs, m => do
      let (_, m, _) ← assign (layout ce) t b POfs.zero v m
      bindParams ce ts E vs m
  | _, _, _, _ => none

/-- What the caller sees of this: the bytes of structures are read. -/
def paramReads (ce : Ctypes.composite_env) : List Ty → List Val → Log
  | t :: ts, v :: vs => CSemantics.Objects.copied (layout ce) t v ++ paramReads ce ts vs
  | _, _ => []

/-- The result at the end of the body. Only main has one if it is not void,
    which is zero. -/
def Function.atEnd (d : Function) : Option Val :=
  if d.name = "main" then some (.Vint I32.zero)
  else if d.ret = .Tvoid then some .Vundef else none

/-- Follow the jumps of an activation. -/
def finish (enter : String → Mem → Option (Out Flow)) (end? : Option Val) :
    Nat → Out Flow → Option (Out Val)
  | _, (.returned v, m, X) => some (v, m, X)
  | _, (.normal, m, X) => (·, m, X) <$> end?
  | n+1, (.jumped l, m, X) => do after X (finish enter end? n (← enter l m))
  | _, _ => none

/-- The objects of an activation: the parameters, which are alive from the
    start, and the local objects, with their sizes. -/
def Function.objects (ce : Ctypes.composite_env) (d : Function) (ls : List Local) :
    List (Nat × Int × Bool) :=
  d.params.zipIdx.map (fun (t, i) => (i, Ctypes.sizeof ce t, true)) ++
    (automatic ls).map fun l => (l.index, Ctypes.sizeof ce l.type, false)

/-- An activation. The caller sees the accesses to objects it could know. -/
def runFunction (ce : Ctypes.composite_env) (symbol : Symbol → Option Block)
    (literal : C.constant → Option Block) (φ : Oracle) (n : Nat) (d : Function) (vs : List Val)
    (m : Mem) : Option (Out Val) := do
  let ls ← nested d.scope d.body
  let (E, m₁) := allocate (d.objects ce ls) m
  let m₂ ← bindParams ce d.params E vs m₁
  let Γ : Ctx := ⟨ce, symbol, literal, φ, E, d.scope.temps⟩
  let (v, m₃, X) ← finish (fun l m => Γ.enclose (resume Γ d.ret n (.label l) d.scope m d.body))
    d.atEnd n (← Γ.enclose (run Γ d.ret n d.scope m₂ d.body))
  let m₄ ← Mem.free_list (exit ((E.drop d.params.length).map (·.2.1)) m₃)
    ((E.take d.params.length).map fun s => (s.2.1, 0, s.2.2))
  return (v, m₄, settle (before m.nextblock (paramReads ce d.params vs ++ X)))

/-- A function of the unit, or one that it only declares. -/
inductive Callee where
  | defined (d : Function)
  | external (x : String) (t : Ty)

/-- One unit of budget is spent on entering a function. The type that the
    caller uses must be that of the definition. `X` says what external
    functions do. -/
def call (X : Model) (ce : Ctypes.composite_env) (symbol : Symbol → Option Block)
    (literal : C.constant → Option Block) (code : Block → Option Callee) : Nat → Oracle
  | 0, _, _, _, _ => none
  | n+1, b, t, vs, m => do
      match ← code b with
      | .defined d =>
          guard (d.type = t)
          runFunction ce symbol literal (call X ce symbol literal code n) n d vs m
      | .external x u =>
          guard (u = t)
          let .Tfunction ts r cc := t | none
          X x (Ctypes.signature_of_type ts r cc) vs m

end LCC.Cparser.ElabProof.Objects
