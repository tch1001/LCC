/-
  Source semantics for units of functions over all integer types, on the
  parser's Cabs tree. Expressions can have side effects, a switch body can
  be any statement, and goto can reach every label of its function.

  Names and objects are kept apart. The environment gives the names in
  scope, and the store has the values. Each declaration in the text of a
  function has its own object, known by the position of the declaration.
  The objects of a block live as long as its execution, so a jump back in
  the same block keeps their values, and a jump into a block finds them
  indeterminate.

  No value means undefined behaviour, a form outside the fragment, or an
  exhausted budget. The budget bounds loop iterations, jumps and call
  depth, not nesting.
-/
import LCC.Cparser.ElabScalarTypes

namespace LCC.Cparser.ElabProof.Scalars

/-! ## Environments and stores -/

structure Var where
  kind : Kind
  loc : Nat

/-- The names in scope, latest first, and the number of variables that
    are declared in the text of the function so far. -/
structure Env where
  vars : List (String × Var) := []
  next : Nat := 0

abbrev Store := Nat → Option Val

def Store.empty : Store := fun _ => none
def Store.set (ρ : Store) (i : Nat) (v : Val) : Store := fun j => if j = i then some v else ρ j

/-- The listed objects become indeterminate. -/
def Store.clear (ρ : Store) (is : List Nat) : Store := fun j => if j ∈ is then none else ρ j

def Env.find (Γ : Env) (x : String) : Option Var := Γ.vars.lookup x

/-- The scope of a name starts here. Its object already exists. -/
def Env.declare (Γ : Env) (x : String) (k : Kind) : Env :=
  ⟨(x, ⟨k, Γ.next⟩) :: Γ.vars, Γ.next + 1⟩

/-- The place after a statement whose text declares `n` variables. -/
def Env.past (Γ : Env) (n : Nat) : Env := ⟨Γ.vars, Γ.next + n⟩

/-! ## Functions in scope -/

structure Sig where
  ret : Kind
  params : List Kind
  deriving DecidableEq

abbrev Sigs := List (String × Sig)

/-- The result of a call by the name of the function. -/
abbrev Call := String → List Val → Option Val

/-! ## Operators -/

inductive Unary where
  | value (op : Cop.unary_operation)
  | plus
  | step (d : Cop.incr_or_decr) (prefixed : Bool)
  | none

def unary : unary_operator → Unary
  | .MINUS => .value .Oneg
  | .BNOT => .value .Onotint
  | .NOT => .value .Onotbool
  | .PLUS => .plus
  | .PREINCR => .step .Incr true
  | .PREDECR => .step .Decr true
  | .POSINCR => .step .Incr false
  | .POSDECR => .step .Decr false
  | .MEMOF | .ADDROF => .none

inductive Binary where
  | value (op : Cop.binary_operation)
  | comma
  | both
  | either
  | assign
  | update (op : Cop.binary_operation)

def binary : binary_operator → Binary
  | .ADD => .value .Oadd | .SUB => .value .Osub | .MUL => .value .Omul
  | .DIV => .value .Odiv | .MOD => .value .Omod | .BAND => .value .Oand
  | .BOR => .value .Oor | .XOR => .value .Oxor
  | .SHL => .value .Oshl | .SHR => .value .Oshr
  | .EQ => .value .Oeq | .NE => .value .One | .LT => .value .Olt
  | .GT => .value .Ogt | .LE => .value .Ole | .GE => .value .Oge
  | .COMMA => .comma | .AND => .both | .OR => .either
  | .ASSIGN => .assign
  | .ADD_ASSIGN => .update .Oadd | .SUB_ASSIGN => .update .Osub
  | .MUL_ASSIGN => .update .Omul | .DIV_ASSIGN => .update .Odiv
  | .MOD_ASSIGN => .update .Omod | .BAND_ASSIGN => .update .Oand
  | .BOR_ASSIGN => .update .Oor | .XOR_ASSIGN => .update .Oxor
  | .SHL_ASSIGN => .update .Oshl | .SHR_ASSIGN => .update .Oshr

/-- The variable that an lvalue names. -/
def place : expression → Option String
  | .VARIABLE x => some x
  | _ => none

/-! ## Unsequenced operands -/

mutual
/-- Every variable that occurs in an expression. -/
def vars : expression → List String
  | .VARIABLE x => [x]
  | .UNARY _ a => vars a
  | .BINARY _ a b => vars a ++ vars b
  | .QUESTION c a b => vars c ++ vars a ++ vars b
  | .CAST _ (.SINGLE_INIT a) => vars a
  | .CALL _ as => varsList as
  | _ => []
termination_by e => sizeOf e
decreasing_by all_goals simp_wf; omega

def varsList : List expression → List String
  | [] => []
  | a :: as => vars a ++ varsList as
termination_by es => sizeOf es
decreasing_by all_goals simp_wf; omega
end

mutual
/-- The variables that some evaluation of an expression may modify. -/
def writes : expression → List String
  | .UNARY op a =>
      match unary op with
      | .step _ _ => (place a).toList ++ writes a
      | _ => writes a
  | .BINARY op a b =>
      match binary op with
      | .assign | .update _ => (place a).toList ++ writes a ++ writes b
      | _ => writes a ++ writes b
  | .QUESTION c a b => writes c ++ writes a ++ writes b
  | .CAST _ (.SINGLE_INIT a) => writes a
  | .CALL _ as => writesList as
  | _ => []
termination_by e => sizeOf e
decreasing_by all_goals simp_wf; omega

def writesList : List expression → List String
  | [] => []
  | a :: as => writes a ++ writesList as
termination_by es => sizeOf es
decreasing_by all_goals simp_wf; omega
end

/-- Neither operand may modify a variable that occurs in the other one.
    C leaves the order of their evaluation open, and gives no meaning to a
    conflict between side effects. The test is static, so a conflict in an
    operand that would be skipped counts as well. -/
def apart (a b : expression) : Bool :=
  (writes a).all (fun x => !(vars b).contains x) && (writes b).all (fun x => !(vars a).contains x)

def apartAll : List expression → Bool
  | [] => true
  | a :: as => as.all (apart a) && apartAll as

/-! ## Expressions -/

/-- The type of an expression, which C fixes without evaluating it. It
    decides the common type of the two branches of a conditional. -/
def kindOf (Δ : Sigs) (Γ : Env) : expression → Option Kind
  | .CONSTANT (.CONST_INT s) => Prod.snd <$> literal s
  | .CONSTANT (.CONST_CHAR .EncNone [_]) => some .IInt
  | .VARIABLE x => Var.kind <$> Γ.find x
  | .UNARY op a =>
      match unary op with
      | .value .Onotbool => some .IInt
      | .value _ | .plus => promote <$> kindOf Δ Γ a
      | .step _ _ => kindOf Δ Γ a
      | .none => none
  | .BINARY op a b =>
      match binary op with
      | .value o => do return binaryKind o (← kindOf Δ Γ a) (← kindOf Δ Γ b)
      | .comma => kindOf Δ Γ b
      | .both | .either => some .IInt
      | .assign | .update _ => kindOf Δ Γ a
  | .QUESTION _ a b => do return usual (← kindOf Δ Γ a) (← kindOf Δ Γ b)
  | .CAST (ss, .JUSTBASE) (.SINGLE_INIT _) => specified ss
  | .CALL (.VARIABLE f) _ => Sig.ret <$> Δ.lookup f
  | _ => none

mutual
/-- The value of an expression, with its type, and the store after its side
    effects. The left operand goes first where C leaves the order open. -/
def evalExpr (Δ : Sigs) (φ : Call) (Γ : Env) (ρ : Store) :
    expression → Option (Value × Store)
  | .CONSTANT (.CONST_INT s) => do
      let (n, k) ← literal s
      return (⟨k, number k n⟩, ρ)
  | .CONSTANT (.CONST_CHAR .EncNone [c]) => do
      return (⟨.IInt, number .IInt (← character c)⟩, ρ)
  | .VARIABLE x => do
      let x ← Γ.find x
      return (⟨x.kind, ← ρ x.loc⟩, ρ)
  | .UNARY op a =>
      match unary op with
      | .value o => do
          let (v, σ) ← evalExpr Δ φ Γ ρ a
          return (← v.unary o, σ)
      | .plus => do
          let (v, σ) ← evalExpr Δ φ Γ ρ a
          return (⟨promote v.kind, v.val⟩, σ)
      | .step d first => do
          let x ← Γ.find (← place a)
          let old : Value := ⟨x.kind, ← ρ x.loc⟩
          let new ← old.step d
          return (if first then new else old, ρ.set x.loc new.val)
      | .none => none
  | .BINARY op a b =>
      match binary op with
      | .value o => do
          guard (apart a b)
          let (v, σ) ← evalExpr Δ φ Γ ρ a
          let (w, τ) ← evalExpr Δ φ Γ σ b
          return (← v.binary o w, τ)
      | .comma => do
          let (_, σ) ← evalExpr Δ φ Γ ρ a
          evalExpr Δ φ Γ σ b
      | .both => do
          let (v, σ) ← evalExpr Δ φ Γ ρ a
          if ← v.truth then
            let (w, τ) ← evalExpr Δ φ Γ σ b
            return (ofBool (← w.truth), τ)
          else return (ofBool false, σ)
      | .either => do
          let (v, σ) ← evalExpr Δ φ Γ ρ a
          if ← v.truth then return (ofBool true, σ)
          else
            let (w, τ) ← evalExpr Δ φ Γ σ b
            return (ofBool (← w.truth), τ)
      | .assign => do
          let name ← place a
          let x ← Γ.find name
          guard (!(writes b).contains name)
          let (v, σ) ← evalExpr Δ φ Γ ρ b
          let w ← v.convert x.kind
          return (w, σ.set x.loc w.val)
      | .update o => do
          let name ← place a
          let x ← Γ.find name
          guard (!(writes b).contains name)
          let (v, σ) ← evalExpr Δ φ Γ ρ b
          let r ← Value.binary o ⟨x.kind, ← σ x.loc⟩ v
          let w ← r.convert x.kind
          return (w, σ.set x.loc w.val)
  | .QUESTION c a b => do
      let k := usual (← kindOf Δ Γ a) (← kindOf Δ Γ b)
      let (v, σ) ← evalExpr Δ φ Γ ρ c
      if ← v.truth then
        let (w, τ) ← evalExpr Δ φ Γ σ a
        return (← w.convert k, τ)
      else
        let (w, τ) ← evalExpr Δ φ Γ σ b
        return (← w.convert k, τ)
  | .CAST (ss, .JUSTBASE) (.SINGLE_INIT a) => do
      let (v, σ) ← evalExpr Δ φ Γ ρ a
      return (← v.convert (← specified ss), σ)
  | .CALL (.VARIABLE f) as =>
      -- A variable hides a function with the same name.
      if (Γ.find f).isSome then none else do
        let sig ← Δ.lookup f
        guard (apartAll as)
        let (vs, σ) ← evalArgs Δ φ Γ ρ as sig.params
        return (⟨sig.ret, ← φ f vs⟩, σ)
  | _ => none
termination_by e => sizeOf e
decreasing_by all_goals simp_wf; omega

/-- Arguments are converted to the types of the parameters. -/
def evalArgs (Δ : Sigs) (φ : Call) (Γ : Env) (ρ : Store) :
    List expression → List Kind → Option (List Val × Store)
  | [], [] => some ([], ρ)
  | a :: as, k :: ks => do
      let (v, σ) ← evalExpr Δ φ Γ ρ a
      let w ← v.convert k
      let (ws, τ) ← evalArgs Δ φ Γ σ as ks
      return (w.val :: ws, τ)
  | _, _ => none
termination_by es => sizeOf es
decreasing_by all_goals simp_wf; omega
end

/-! ## Declarations -/

/-- The number of variables that a declaration introduces. -/
def width : definition → Nat
  | .DECDEF (_, ns) _ => ns.length
  | _ => 0

mutual
/-- The number of variables declared anywhere in a statement. -/
def size : statement → Nat
  | .DEFINITION d => width d
  | .LABEL _ s _ | .CASE _ s _ | .DEFAULT s _ | .WHILE _ s _ | .DOWHILE _ s _
  | .SWITCH _ s _ | .If _ s none _ => size s
  | .If _ a (some b) _ => size a + size b
  | .FOR (some (.FC_DECL d)) _ _ s _ => width d + size s
  | .FOR _ _ _ s _ => size s
  | .BLOCK ss _ => sizeList ss
  | _ => 0
termination_by s => sizeOf s
decreasing_by all_goals simp_wf; omega

def sizeList : List statement → Nat
  | [] => 0
  | s :: ss => size s + sizeList ss
termination_by ss => sizeOf ss
decreasing_by all_goals simp_wf; omega
end

/-- The objects of the variables declared directly in a block. -/
def locals (b : Nat) : List statement → List Nat
  | [] => []
  | .DEFINITION d :: ss => List.range' b (width d) ++ locals (b + width d) ss
  | s :: ss => locals (b + size s) ss

/-- The scopes after a declaration that a jump has passed over. -/
def skipName (k : Kind) (Γ : Env) : init_name → Option Env
  | .Init_name (.Name x .JUSTBASE [] _) _ => some (Γ.declare x k)
  | _ => none

def skipDecl (Γ : Env) : definition → Option Env
  | .DECDEF (ss, ns) _ => do ns.foldlM (skipName (← specified ss)) Γ
  | _ => none

/-- An initializer is an assignment in the scope of the new variable.
    Without one the object becomes indeterminate. -/
def declareName (Δ : Sigs) (φ : Call) (k : Kind) (Γ : Env) (ρ : Store) :
    init_name → Option (Env × Store)
  | .Init_name (.Name x .JUSTBASE [] _) .NO_INIT => some (Γ.declare x k, ρ.clear [Γ.next])
  | .Init_name (.Name x .JUSTBASE [] _) (.SINGLE_INIT e) => do
      let (_, σ) ← evalExpr Δ φ (Γ.declare x k) ρ (.BINARY .ASSIGN (.VARIABLE x) e)
      return (Γ.declare x k, σ)
  | _ => none

def declareNames (Δ : Sigs) (φ : Call) (k : Kind) (Γ : Env) (ρ : Store) :
    List init_name → Option (Env × Store)
  | [] => some (Γ, ρ)
  | n :: ns => do
      let (Γ', σ) ← declareName Δ φ k Γ ρ n
      declareNames Δ φ k Γ' σ ns

def declare (Δ : Sigs) (φ : Call) (Γ : Env) (ρ : Store) : definition → Option (Env × Store)
  | .DECDEF (ss, ns) _ => do declareNames Δ φ (← specified ss) Γ ρ ns
  | _ => none

/-! ## Statements -/

/-- How a statement ends. The label of a jump is looked up further out. -/
inductive Flow where
  | normal (ρ : Store)
  | broken (ρ : Store)
  | continued (ρ : Store)
  | returned (v : Val)
  | jumped (l : String) (ρ : Store)

/-- Go on after a normal end. -/
def andThen (o : Flow) (k : Store → Option Flow) : Option Flow :=
  match o with
  | .normal ρ => k ρ
  | o => some o

/-- Go on after one execution of a loop body. -/
def again (o : Flow) (k : Store → Option Flow) : Option Flow :=
  match o with
  | .normal ρ | .continued ρ => k ρ
  | .broken ρ => some (.normal ρ)
  | o => some o

/-- A break in a switch body ends the switch. -/
def switched : Flow → Flow
  | .broken ρ => .normal ρ
  | o => o

def loop (head : Store → Option (Bool × Store)) (body : Store → Option Flow)
    (next : Store → Option Store) : Nat → Store → Option Flow
  | 0, _ => none
  | n+1, ρ => do
      let (b, σ) ← head ρ
      if b then again (← body σ) (fun τ => do loop head body next n (← next τ))
      else return .normal σ

/-- The end of a block ends the life of its objects `is`. A jump to a
    label inside the block does not leave it. -/
def leave (is : List Nat) (inside : String → Bool) : Flow → Flow
  | .normal ρ => .normal (ρ.clear is)
  | .broken ρ => .broken (ρ.clear is)
  | .continued ρ => .continued (ρ.clear is)
  | .returned v => .returned v
  | .jumped l ρ => .jumped l (if inside l then ρ else ρ.clear is)

/-- A place inside a statement where execution can start. A case has the
    value of the selector, whose promoted type has 64 bits or 32. -/
inductive Target where
  | label (l : String)
  | case (long : Bool) (z : Int)
  | default

/-- The number that an integer value is compared with in a switch. -/
def Value.number (a : Value) : Option (Bool × Int) :=
  match a.val with
  | .Vint n => if wide a.kind then none else some (false, I32.unsigned n)
  | .Vlong n => if wide a.kind then some (true, I64.unsigned n) else none
  | _ => none

/-- A constant of a case label, converted to the type of the selector. A
    constant expression has no variables and calls no function. -/
def caseValue (long : Bool) (e : expression) : Option Int := do
  let (v, _) ← evalExpr [] (fun _ _ => none) {} .empty e
  let w ← v.convert (if long then .ILongLong else .IInt)
  return (← w.number).2

/-- Execution starts here for a case with this value. -/
def Target.hitsCase (t : Target) (e : expression) : Bool :=
  match t with
  | .case long z => caseValue long e == some z
  | _ => false

def Target.hitsLabel (t : Target) (l : String) : Bool :=
  match t with
  | .label l' => l' == l
  | _ => false

def Target.hitsDefault : Target → Bool
  | .default => true
  | _ => false

/-- A label is visible in the whole function. A case belongs to the
    nearest enclosing switch. -/
def Target.deep : Target → Bool
  | .label _ => true
  | _ => false

mutual
/-- The target lies in the statement. -/
def holds (t : Target) : statement → Bool
  | .LABEL l s _ => t.hitsLabel l || holds t s
  | .CASE e s _ => t.hitsCase e || holds t s
  | .DEFAULT s _ => t.hitsDefault || holds t s
  | .If _ a none _ => holds t a
  | .If _ a (some b) _ => holds t a || holds t b
  | .WHILE _ b _ | .DOWHILE _ b _ | .FOR _ _ _ b _ => holds t b
  | .SWITCH _ b _ => t.deep && holds t b
  | .BLOCK ss _ => holdsList t ss
  | _ => false
termination_by s => sizeOf s
decreasing_by all_goals simp_wf; omega

def holdsList (t : Target) : List statement → Bool
  | [] => false
  | s :: ss => holds t s || holdsList t ss
termination_by ss => sizeOf ss
decreasing_by all_goals simp_wf; omega
end

/-- Where a switch body starts: at the matching case, else at default,
    else nowhere. -/
def select (long : Bool) (z : Int) (b : statement) : Option Target :=
  if holds (.case long z) b then some (.case long z)
  else if holds .default b then some .default else none

/-- An omitted test is true. -/
def test (Δ : Sigs) (φ : Call) (Γ : Env) (a : Option expression) (ρ : Store) :
    Option (Bool × Store) :=
  match a with
  | none => some (true, ρ)
  | some a => do
      let (v, σ) ← evalExpr Δ φ Γ ρ a
      return (← v.truth, σ)

def action (Δ : Sigs) (φ : Call) (Γ : Env) (a : Option expression) (ρ : Store) : Option Store :=
  match a with
  | none => some ρ
  | some a => Prod.snd <$> evalExpr Δ φ Γ ρ a

mutual
/-- Statements of one activation of a function with result type `R`. -/
def run (Δ : Sigs) (φ : Call) (R : Kind) (n : Nat) (Γ : Env) (ρ : Store) :
    statement → Option Flow
  | .NOP _ => some (.normal ρ)
  | .COMPUTATION e _ => do
      let (_, σ) ← evalExpr Δ φ Γ ρ e
      return .normal σ
  | .RETURN (some e) _ => do
      let (v, _) ← evalExpr Δ φ Γ ρ e
      return .returned (← v.convert R).val
  | .BREAK _ => some (.broken ρ)
  | .CONTINUE _ => some (.continued ρ)
  | .GOTO l _ => some (.jumped l ρ)
  | .LABEL _ s _ | .CASE _ s _ | .DEFAULT s _ => run Δ φ R n Γ ρ s
  | .If c a none _ => do
      let (b, σ) ← test Δ φ Γ (some c) ρ
      if b then run Δ φ R n Γ σ a else return .normal σ
  | .If c a (some e) _ => do
      let (b, σ) ← test Δ φ Γ (some c) ρ
      if b then run Δ φ R n Γ σ a else run Δ φ R n (Γ.past (size a)) σ e
  | .WHILE c b _ => loop (test Δ φ Γ (some c)) (fun σ => run Δ φ R n Γ σ b) some n ρ
  | .DOWHILE c b _ => do
      again (← run Δ φ R n Γ ρ b)
        (loop (test Δ φ Γ (some c)) (fun σ => run Δ φ R n Γ σ b) some n)
  | .FOR none c j b _ =>
      loop (test Δ φ Γ c) (fun σ => run Δ φ R n Γ σ b) (action Δ φ Γ j) n ρ
  | .FOR (some (.FC_EXP e)) c j b _ => do
      loop (test Δ φ Γ c) (fun σ => run Δ φ R n Γ σ b) (action Δ φ Γ j) n
        (← action Δ φ Γ (some e) ρ)
  | .FOR (some (.FC_DECL d)) c j b _ =>
      -- The declared variables live as long as the loop.
      let is := List.range' Γ.next (width d)
      leave is (fun l => holds (.label l) b) <$> do
        let (Θ, σ) ← declare Δ φ Γ (ρ.clear is) d
        loop (test Δ φ Θ c) (fun τ => run Δ φ R n Θ τ b) (action Δ φ Θ j) n σ
  | .SWITCH e b _ => do
      let (v, σ) ← evalExpr Δ φ Γ ρ e
      let (long, z) ← v.number
      match select long z b with
      | none => return .normal σ
      | some t => switched <$> resume Δ φ R n t Γ σ b
  | .BLOCK ss _ =>
      leave (locals Γ.next ss) (fun l => holdsList (.label l) ss) <$>
        runList Δ φ R n Γ (ρ.clear (locals Γ.next ss)) ss
  | _ => none
termination_by s => (sizeOf s, 0)
decreasing_by all_goals simp_wf; omega

def runList (Δ : Sigs) (φ : Call) (R : Kind) (n : Nat) (Γ : Env) (ρ : Store) :
    List statement → Option Flow
  | [] => some (.normal ρ)
  | .DEFINITION d :: ss => do
      let (Θ, σ) ← declare Δ φ Γ ρ d
      runList Δ φ R n Θ σ ss
  | s :: ss => do
      andThen (← run Δ φ R n Γ ρ s) (fun σ => runList Δ φ R n (Γ.past (size s)) σ ss)
termination_by ss => (sizeOf ss, 0)
decreasing_by all_goals simp_wf; omega

/-- Execution of a statement from a target inside it. -/
def resume (Δ : Sigs) (φ : Call) (R : Kind) (n : Nat) (t : Target) (Γ : Env) (ρ : Store) :
    statement → Option Flow
  | .LABEL l s _ => if t.hitsLabel l then run Δ φ R n Γ ρ s else resume Δ φ R n t Γ ρ s
  | .CASE e s _ => if t.hitsCase e then run Δ φ R n Γ ρ s else resume Δ φ R n t Γ ρ s
  | .DEFAULT s _ => if t.hitsDefault then run Δ φ R n Γ ρ s else resume Δ φ R n t Γ ρ s
  | .If _ a none _ => if holds t a then resume Δ φ R n t Γ ρ a else none
  | .If _ a (some b) _ =>
      if holds t a then resume Δ φ R n t Γ ρ a
      else resume Δ φ R n t (Γ.past (size a)) ρ b
  | .WHILE c b _ | .DOWHILE c b _ => do
      again (← resume Δ φ R n t Γ ρ b)
        (loop (test Δ φ Γ (some c)) (fun σ => run Δ φ R n Γ σ b) some n)
  | .FOR (some (.FC_DECL d)) c j b _ =>
      leave (List.range' Γ.next (width d)) (fun l => holds (.label l) b) <$> do
        guard (holds t b)
        let Θ ← skipDecl Γ d
        again (← resume Δ φ R n t Θ ρ b) (fun σ => do
          loop (test Δ φ Θ c) (fun τ => run Δ φ R n Θ τ b) (action Δ φ Θ j) n
            (← action Δ φ Θ j σ))
  | .FOR _ c j b _ => do
      again (← resume Δ φ R n t Γ ρ b) (fun σ => do
        loop (test Δ φ Γ c) (fun τ => run Δ φ R n Γ τ b) (action Δ φ Γ j) n
          (← action Δ φ Γ j σ))
  | .SWITCH _ b _ => if t.deep then switched <$> resume Δ φ R n t Γ ρ b else none
  | .BLOCK ss _ =>
      leave (locals Γ.next ss) (fun l => holdsList (.label l) ss) <$>
        resumeList Δ φ R n t Γ ρ ss
  | _ => none
termination_by s => (sizeOf s, 0)
decreasing_by all_goals simp_wf; omega

def resumeList (Δ : Sigs) (φ : Call) (R : Kind) (n : Nat) (t : Target) (Γ : Env) (ρ : Store) :
    List statement → Option Flow
  | [] => none
  | .DEFINITION d :: ss => do resumeList Δ φ R n t (← skipDecl Γ d) ρ ss
  | s :: ss =>
      if holds t s then do
        andThen (← resume Δ φ R n t Γ ρ s)
          (fun σ => runList Δ φ R n (Γ.past (size s)) σ ss)
      else resumeList Δ φ R n t (Γ.past (size s)) ρ ss
termination_by ss => (sizeOf ss, 0)
decreasing_by all_goals simp_wf; omega
end

/-! ## Functions and units -/

structure Function where
  name : String
  ret : Kind
  params : List (String × Kind)
  body : statement

def Function.sig (d : Function) : Sig := ⟨d.ret, d.params.map Prod.snd⟩

def param : parameter → Option (String × Kind)
  | .PARAM ss (some x) .JUSTBASE [] _ => (x, ·) <$> specified ss
  | _ => none

def paramList : List parameter → Option (List (String × Kind))
  | [.PARAM [.SpecType .Tvoid] none .JUSTBASE [] _] => some []
  | ps => ps.mapM param

/-- Storage classes, inline, attributes, variable arguments and old-style
    parameters are not supported. -/
def function : definition → Option Function
  | .FUNDEF ss (.Name f (.PROTO .JUSTBASE (ps, false)) [] _) [] (.BLOCK body l) _ => do
      return ⟨f, ← specified ss, ← paramList ps, .BLOCK body l⟩
  | _ => none

/-- A declaration of a function or its definition. -/
inductive Item where
  | declare (name : String) (sig : Sig)
  | define (d : Function)

/-- The parameters of a prototype need no names. -/
def paramType : parameter → Option Kind
  | .PARAM ss _ .JUSTBASE [] _ => specified ss
  | _ => none

def paramTypes : List parameter → Option (List Kind)
  | [.PARAM [.SpecType .Tvoid] none .JUSTBASE [] _] => some []
  | ps => ps.mapM paramType

def prototype (ret : Kind) : init_name → Option Item
  | .Init_name (.Name f (.PROTO .JUSTBASE (ps, false)) [] _) .NO_INIT => do
      return .declare f ⟨ret, ← paramTypes ps⟩
  | _ => none

/-- An extern in front of a prototype has no effect. -/
def external : List spec_elem → List spec_elem
  | .SpecStorage .EXTERN :: ss => ss
  | ss => ss

/-- One declaration can introduce several functions. -/
def items : definition → Option (List Item)
  | .DECDEF (ss, ns) _ => do ns.mapM (prototype (← specified (external ss)))
  | d => do return [.define (← function d)]

def sourceItems (src : List definition) : Option (List Item) := List.flatten <$> src.mapM items

/-- A repeated declaration must have the same type. -/
def enter (S : Sigs) (x : String) (s : Sig) : Option Sigs :=
  if (S.lookup x).all (· = s) then some ((x, s) :: S) else none

/-- The functions of a unit, each with the functions declared before its
    body. It is itself one of them. -/
abbrev Code := List (Function × Sigs)

def scopes (S : Sigs) : List Item → Option Code
  | [] => some []
  | .declare x s :: is => do scopes (← enter S x s) is
  | .define d :: is => do
      let T ← enter S d.name d.sig
      return (d, T) :: (← scopes T is)

def Code.find (G : Code) (x : String) : Option (Function × Sigs) := G.find? (·.1.name == x)

/-- Parameters are the first objects of an activation. -/
def bindParams (Γ : Env) (ρ : Store) : List (String × Kind) → List Val → Option (Env × Store)
  | [], [] => some (Γ, ρ)
  | (x, k) :: ps, v :: vs => bindParams (Γ.declare x k) (ρ.set Γ.next v) ps vs
  | _, _ => none

/-- Follow the jumps of an activation. The last argument is the result at
    the end of the body. -/
def finish (enter : String → Store → Option Flow) (end? : Option Val) : Nat → Flow → Option Val
  | _, .returned v => some v
  | _, .normal _ => end?
  | n+1, .jumped l ρ => do finish enter end? n (← enter l ρ)
  | _, _ => none

/-- Only main has a result at the end of its body, which is zero. -/
def atEnd (d : Function) : Option Val :=
  if d.name = "main" then some (.Vint I32.zero) else none

def runFunction (S : Sigs) (φ : Call) (n : Nat) (d : Function) (vs : List Val) :
    Option Val := do
  let (Γ, ρ) ← bindParams {} .empty d.params vs
  finish (fun l σ => resume S φ d.ret n (.label l) Γ σ d.body) (atEnd d) n
    (← run S φ d.ret n Γ ρ d.body)

/-- One unit of budget is spent on entering a function. -/
def invoke (G : Code) : Nat → Call
  | 0 => fun _ _ => none
  | n+1 => fun f vs => do
      let (d, S) ← G.find f
      runFunction S (invoke G n) n d vs

/-! The static rules of C that the evaluator does not look at. -/

mutual
def labels : statement → List String
  | .LABEL l s _ => l :: labels s
  | .CASE _ s _ | .DEFAULT s _ | .WHILE _ s _ | .DOWHILE _ s _ | .FOR _ _ _ s _
  | .SWITCH _ s _ | .If _ s none _ => labels s
  | .If _ a (some b) _ => labels a ++ labels b
  | .BLOCK ss _ => labelsList ss
  | _ => []
termination_by s => sizeOf s
decreasing_by all_goals simp_wf; omega

def labelsList : List statement → List String
  | [] => []
  | s :: ss => labels s ++ labelsList ss
termination_by ss => sizeOf ss
decreasing_by all_goals simp_wf; omega
end

mutual
/-- The labels that goto statements name. -/
def targets : statement → List String
  | .GOTO l _ => [l]
  | .LABEL _ s _ | .CASE _ s _ | .DEFAULT s _ | .WHILE _ s _ | .DOWHILE _ s _ | .FOR _ _ _ s _
  | .SWITCH _ s _ | .If _ s none _ => targets s
  | .If _ a (some b) _ => targets a ++ targets b
  | .BLOCK ss _ => targetsList ss
  | _ => []
termination_by s => sizeOf s
decreasing_by all_goals simp_wf; omega

def targetsList : List statement → List String
  | [] => []
  | s :: ss => targets s ++ targetsList ss
termination_by ss => sizeOf ss
decreasing_by all_goals simp_wf; omega
end

mutual
/-- Break and continue stand in a loop, or break in a switch. A case or
    default label belongs to a switch. -/
def placed (loop sw : Bool) : statement → Bool
  | .BREAK _ => loop || sw
  | .CONTINUE _ => loop
  | .CASE _ s _ | .DEFAULT s _ => sw && placed loop sw s
  | .LABEL _ s _ | .If _ s none _ => placed loop sw s
  | .If _ a (some b) _ => placed loop sw a && placed loop sw b
  | .WHILE _ s _ | .DOWHILE _ s _ | .FOR _ _ _ s _ => placed true sw s
  | .SWITCH _ s _ => placed loop true s
  | .BLOCK ss _ => placedList loop sw ss
  | _ => true
termination_by s => sizeOf s
decreasing_by all_goals simp_wf; omega

def placedList (loop sw : Bool) : List statement → Bool
  | [] => true
  | s :: ss => placed loop sw s && placedList loop sw ss
termination_by ss => sizeOf ss
decreasing_by all_goals simp_wf; omega
end

def Function.Wellformed (d : Function) : Prop :=
  (d.params.map Prod.fst).Nodup ∧ (labels d.body).Nodup ∧
    (∀ l ∈ targets d.body, l ∈ labels d.body) ∧ placed false false d.body = true

instance {d : Function} : Decidable d.Wellformed := by
  unfold Function.Wellformed; infer_instance

/-- Functions have distinct names. One of them is main, without parameters
    and with an int result. -/
def Wellformed (G : Code) : Prop :=
  (G.map (·.1.name)).Nodup ∧
  (∃ d ∈ G, d.1.name = "main" ∧ d.1.ret = .IInt ∧ d.1.params = []) ∧
  ∀ d ∈ G, d.1.Wellformed

instance {G} : Decidable (Wellformed G) := by unfold Wellformed; infer_instance

def sourceUnit (src : List definition) : Option Code := do
  let G ← scopes [] (← sourceItems src)
  if Wellformed G then return G else none

/-- The exit value of a unit. -/
def evalProgram (n : Nat) (src : List definition) : Option Int32 := do
  let G ← sourceUnit src
  let (main, S) ← G.find "main"
  let .Vint v ← runFunction S (invoke G n) n main [] | none
  return v

end LCC.Cparser.ElabProof.Scalars
