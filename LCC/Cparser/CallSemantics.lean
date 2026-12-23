/-
  Typed C units of several int functions with direct calls. This is the
  shared interface between elaboration, the C-to-C passes and C2C.

  An activation owns its store. A call therefore cannot change any local
  of its caller, and an expression meets its calls only through a partial
  function from callee and arguments to a result. That function is a
  parameter of every rule below. `call` closes the loop with a budget.
  A missing value stands for undefined behaviour, an unsupported form or
  an exhausted budget, and is never turned into a result.
-/
import LCC.Cparser.ScopedLoopSemantics

namespace LCC.Cparser.CSemantics.Calls
open Loops (Flow sequence repeatFrom liftOutcome)

/-- The result of calling the function with a given stamp. -/
abbrev Oracle := Nat → List Int32 → Option Int32

/-- The only object type in the fragment. -/
abbrev intTy : C.typ := .TInt .IInt []

/-- The type Elab gives to the callee of a direct call. -/
abbrev funTy (ps : List (C.ident × C.typ)) : C.typ := .TFun intTy (some ps) false []

/- The operands of an operator and the arguments of a call are evaluated
   from left to right. All arguments have values before the call. The rules
   without calls are those of `CSemantics.evalExp`. -/
mutual
def evalExp (φ : Oracle) (ρ : Nat → Option Int32) : C.exp → Option Int32
  | .mk (.EConst (.CInt n .IInt _)) (.TInt .IInt []) => some (I32.repr n)
  | .mk (.EVar id) (.TInt .IInt []) => ρ id.stamp
  | .mk (.EUnop op e) (.TInt .IInt []) => do unary op (← evalExp φ ρ e)
  | .mk (.EBinop op a b (.TInt .IInt [])) (.TInt .IInt []) => do
      binary op (← evalExp φ ρ a) (fun _ => evalExp φ ρ b)
  | .mk (.EConditional c t f) (.TInt .IInt []) => do
      if (← evalExp φ ρ c) == I32.zero then evalExp φ ρ f else evalExp φ ρ t
  | .mk (.ECast (.TInt .IInt []) e) (.TInt .IInt []) => evalExp φ ρ e
  | .mk (.ECall (.mk (.EVar id) (.TFun (.TInt .IInt []) (some _) false [])) args)
      (.TInt .IInt []) => do φ id.stamp (← evalArgs φ ρ args)
  | _ => none

def evalArgs (φ : Oracle) (ρ : Nat → Option Int32) : List C.exp → Option (List Int32)
  | [] => some []
  | a :: as => do
      let v ← evalExp φ ρ a
      let vs ← evalArgs φ ρ as
      return v :: vs
end

/-- As in CSemantics, assignment is an effect of an expression statement
    whose destination is a declared int variable. -/
def execCore (φ : Oracle) (ρ : Store) : C.exp → Option Store
  | .mk (.EBinop .Oassign (.mk (.EVar id) (.TInt .IInt [])) rhs (.TInt .IInt []))
      (.TInt .IInt []) => do write ρ id.stamp (← evalExp φ (read ρ) rhs)
  | e => do
      let _ ← evalExp φ (read ρ) e
      return ρ

def execExp (φ : Oracle) (ρ : Store) (e : C.exp) : Option Store :=
  execCore φ ρ (lowerEffect e)

def declare (φ : Oracle) (ρ : Store) : C.decl → Option Store
  | .mk .Storage_auto id (.TInt .IInt []) init => do
      guard (ρ.lookup id.stamp).isNone
      let v ← match init with
        | none => pure none
        | some (.Init_single e) => some <$> evalExp φ (read ρ) e
        | _ => none
      return (id.stamp, v) :: ρ
  | _ => none

/-- The linear form of a switch body and the choice of the first operation
    do not depend on calls and are shared with CSemantics. -/
def runArm (φ : Oracle) (ρ : Store) : List SwitchOp → Option Outcome
  | [] | .stop :: _ => some (.normal ρ)
  | .caseOf _ :: rest | .fallback :: rest => runArm φ ρ rest
  | .ret e :: _ => .returned <$> evalExp φ (read ρ) e
  | .effect e :: rest => do runArm φ (← execExp φ ρ e) rest

def evalSwitch (φ : Oracle) (ρ : Store) (e : C.exp) (body : C.stmt) : Option Outcome := do
  let v ← evalExp φ (read ρ) e
  let ops ← switchOps body
  runArm φ ρ (selectTarget v (defaultTarget ops) ops)

def test (φ : Oracle) (ρ : Store) (a : C.exp) : Option Bool :=
  (evalExp φ (read ρ) a).map (· != I32.zero)

/-- The clauses of a for loop are skips or expression statements. Elab
    puts a declaration in a clause into an enclosing block. -/
def action (φ : Oracle) (ρ : Store) : C.stmt → Option Store
  | .mk .Sskip _ => some ρ
  | .mk (.Sdo e) _ => execExp φ ρ e
  | _ => none

/-- Statements of one activation. The budget bounds nesting and loop
    iterations and is available to every sibling. A block ends the
    lifetimes of its declarations. The rules suit the tree before local
    hoisting as well as after it, where blocks no longer occur. -/
def run (φ : Oracle) : Nat → Store → C.stmt → Option Flow
  | 0, _, _ => none
  | n+1, ρ, s =>
    match s with
    | .mk .Sskip _ => some (.normal ρ)
    | .mk (.Sdo e) _ => Flow.normal <$> execExp φ ρ e
    | .mk (.Sdecl d) _ => Flow.normal <$> declare φ ρ d
    | .mk (.Sreturn (some e)) _ => Flow.returned <$> evalExp φ (read ρ) e
    | .mk (.Sswitch e body) _ => liftOutcome <$> evalSwitch φ ρ e body
    | .mk (.Sblock ss) _ =>
        ScopedLoops.leave ρ <$> TypedLoops.blockWith (run φ n) ρ ss
    | .mk .Sbreak _ => some (.broken ρ)
    | .mk .Scontinue _ => some (.continued ρ)
    | .mk (.Sseq s t) _ => do
        sequence (← run φ n ρ s) (fun σ => run φ n σ t)
    | .mk (.Sif a t f) _ => do
        if ← test φ ρ a then run φ n ρ t else run φ n ρ f
    | .mk (.Swhile a b) _ => do
        if ← test φ ρ a then repeatFrom (← run φ n ρ b) (fun σ => run φ n σ s)
        else return .normal ρ
    | .mk (.Sdowhile b a) _ => do
        repeatFrom (← run φ n ρ b) fun σ => do
          if ← test φ σ a then run φ n σ s else return .normal σ
    | .mk (.Sfor i a j b) loc => do
        let σ ← action φ ρ i
        if ← test φ σ a then
          repeatFrom (← run φ n σ b) fun τ => do
            let τ' ← action φ τ j
            run φ n τ' (.mk (.Sfor (.mk .Sskip loc) a j b) loc)
        else return .normal σ
    | _ => none

/-! ## Functions -/

/-- The definitions of a unit by stamp, in source order. -/
abbrev Funs := List (Nat × C.fundef)

def functions : C.program → Funs
  | [] => []
  | ⟨.Gfundef f, _⟩ :: gs => (f.fd_name.stamp, f) :: functions gs
  | _ :: gs => functions gs

/-- An external, non-inline function without attributes or variable
    arguments whose result is an int. -/
def header (f : C.fundef) : Bool :=
  f.fd_storage == .Storage_default && !f.fd_inline && f.fd_attrib.isEmpty &&
    !f.fd_vararg && (match f.fd_ret with | .TInt .IInt [] => true | _ => false)

/-- Parameters are initialized locals. The number of arguments must match
    and no stamp may be bound twice. -/
def bindParams (ρ : Store) : List (C.ident × C.typ) → List Int32 → Option Store
  | [], [] => some ρ
  | (id, .TInt .IInt []) :: ps, v :: vs => do
      guard (ρ.lookup id.stamp).isNone
      bindParams ((id.stamp, some v) :: ρ) ps vs
  | _, _ => none

/-- The store of a new activation. It starts from nothing, so neither the
    caller nor an earlier activation of the same function is visible. -/
def enter (f : C.fundef) (vs : List Int32) : Option Store := do
  guard (header f)
  let ρ ← bindParams [] f.fd_params vs
  f.fd_locals.foldlM enterLocal ρ

/-- Only a return statement gives a result. Falling off the end gives none,
    also in main, where Elab has already appended `return 0`. -/
def runFun (φ : Oracle) (n : Nat) (f : C.fundef) (vs : List Int32) : Option Int32 := do
  let ρ ← enter f vs
  let .returned v ← run φ n ρ f.fd_body | none
  return v

/-- One unit of budget is spent on entering a function. The body and all
    calls it makes share the remaining budget. -/
def call (E : Funs) : Nat → Oracle
  | 0, _, _ => none
  | n+1, i, vs => do runFun (call E n) n (← E.lookup i) vs

/-- The unique main is entered without arguments. -/
def runProgram (n : Nat) (p : C.program) : Option Int32 := do
  let [f] ← findMain p | none
  runFun (call (functions p) n) n f []

/-! ## The static fragment

  The check depends on syntax alone. It looks at untaken branches and
  uncalled functions as well. It makes no claim about definedness. -/

/-- The functions in scope with their arities, latest first. -/
abbrev Sigs := List (C.ident × Nat)

def intParam : C.ident × C.typ → Bool
  | (_, .TInt .IInt []) => true
  | _ => false

def arithmetic : C.binary_operator → Bool
  | .Oadd | .Osub | .Omul | .Odiv | .Omod | .Oand | .Oor | .Oxor | .Oshl | .Oshr
  | .Oeq | .One | .Olt | .Ogt | .Ole | .Oge | .Ologand | .Ologor | .Ocomma => true
  | _ => false

mutual
/-- `Γ` has the callable functions and `ids` the variables in scope.
    Both are compared by name and stamp. -/
def expOk (Γ : Sigs) (ids : List C.ident) : C.exp → Bool
  | .mk (.EConst (.CInt _ .IInt _)) (.TInt .IInt []) => true
  | .mk (.EVar id) (.TInt .IInt []) => ids.contains id
  | .mk (.EUnop op e) (.TInt .IInt []) =>
      (op == .Oplus || op == .Ominus || op == .Onot || op == .Olognot) && expOk Γ ids e
  | .mk (.EBinop op a b (.TInt .IInt [])) (.TInt .IInt []) =>
      arithmetic op && expOk Γ ids a && expOk Γ ids b
  | .mk (.EConditional c t f) (.TInt .IInt []) =>
      expOk Γ ids c && expOk Γ ids t && expOk Γ ids f
  | .mk (.ECast (.TInt .IInt []) e) (.TInt .IInt []) => expOk Γ ids e
  | .mk (.ECall (.mk (.EVar id) (.TFun (.TInt .IInt []) (some ps) false [])) args)
      (.TInt .IInt []) =>
      ps.all intParam && ps.length == args.length &&
        Γ.lookup id == some args.length && argsOk Γ ids args
  | _ => false

def argsOk (Γ : Sigs) (ids : List C.ident) : List C.exp → Bool
  | [] => true
  | a :: as => expOk Γ ids a && argsOk Γ ids as
end

def effectOk (Γ : Sigs) (ids : List C.ident) (e : C.exp) : Bool :=
  match lowerEffect e with
  | .mk (.EBinop .Oassign (.mk (.EVar id) (.TInt .IInt [])) rhs (.TInt .IInt []))
      (.TInt .IInt []) => ids.contains id && expOk Γ ids rhs
  | a => expOk Γ ids a

def declOk (Γ : Sigs) (ids : List C.ident) : C.decl → Bool
  | .mk .Storage_auto _ (.TInt .IInt []) none => true
  | .mk .Storage_auto _ (.TInt .IInt []) (some (.Init_single e)) => expOk Γ ids e
  | _ => false

def clauseOk (Γ : Sigs) (ids : List C.ident) : C.stmt → Bool
  | .mk .Sskip _ => true
  | .mk (.Sdo e) _ => effectOk Γ ids e
  | _ => false

def opOk (Γ : Sigs) (ids : List C.ident) : SwitchOp → Bool
  | .effect e => effectOk Γ ids e
  | .ret e => expOk Γ ids e
  | _ => true

def switchOk (Γ : Sigs) (ids : List C.ident) (body : C.stmt) : Bool :=
  match switchOps body with
  | some ops => ops.all (opOk Γ ids)
  | none => false

mutual
def stmtOk (Γ : Sigs) (ids : List C.ident) : C.stmt → Bool
  | .mk .Sskip _ | .mk .Sbreak _ | .mk .Scontinue _ => true
  | .mk (.Sdo e) _ => effectOk Γ ids e
  | .mk (.Sreturn (some e)) _ => expOk Γ ids e
  | .mk (.Sseq s t) _ => stmtOk Γ ids s && stmtOk Γ ids t
  | .mk (.Sif a s t) _ => expOk Γ ids a && stmtOk Γ ids s && stmtOk Γ ids t
  | .mk (.Swhile a b) _ | .mk (.Sdowhile b a) _ => expOk Γ ids a && stmtOk Γ ids b
  | .mk (.Sfor i a j b) _ =>
      clauseOk Γ ids i && expOk Γ ids a && clauseOk Γ ids j && stmtOk Γ ids b
  | .mk (.Sswitch e body) _ => expOk Γ ids e && switchOk Γ ids body
  | .mk (.Sblock ss) _ => blockOk Γ ids ss
  | _ => false

/-- A declaration is in scope in the rest of its own block only. -/
def blockOk (Γ : Sigs) (ids : List C.ident) : List C.stmt → Bool
  | [] => true
  | .mk (.Sdecl d) _ :: ss => declOk Γ ids d && blockOk Γ (d.id :: ids) ss
  | s :: ss => stmtOk Γ ids s && blockOk Γ ids ss
end

/-- The names bound on entry, the parameters first. -/
def frameIds (f : C.fundef) : List C.ident :=
  f.fd_params.map Prod.fst ++ f.fd_locals.map C.decl.id

/-- A local declared by the function header has no initializer. -/
def slotOk (d : C.decl) : Bool := d.init.isNone && declOk [] [] d

def funOk (Γ : Sigs) (f : C.fundef) : Bool :=
  header f && f.fd_params.all intParam && f.fd_locals.all slotOk &&
    decide ((frameIds f).map C.ident.name).Nodup &&
    decide ((frameIds f).map C.ident.stamp).Nodup &&
    stmtOk Γ (frameIds f) f.fd_body

def fresh (Γ : Sigs) (id : C.ident) : Bool :=
  Γ.all fun p => p.1.name != id.name && p.1.stamp != id.stamp

/-- A function may call itself and the functions defined before it. The
    declaration of a builtin added by Unblock is not callable. -/
def unitOk (Γ : Sigs) : C.program → Bool
  | [] => Γ.any fun p => p.1.name == "main" && p.2 == 0
  | ⟨.Gfundef f, _⟩ :: gs =>
      let Γ' := (f.fd_name, f.fd_params.length) :: Γ
      fresh Γ f.fd_name && funOk Γ' f && unitOk Γ' gs
  | ⟨.Gdecl (.mk .Storage_extern id _ none), _⟩ :: gs =>
      fresh Γ id && id.name != "main" && unitOk Γ gs
  | _ => false

/-- The supported units, with functions defined before use and one main. -/
def shape (p : C.program) : Bool := unitOk [] p

end LCC.Cparser.CSemantics.Calls
