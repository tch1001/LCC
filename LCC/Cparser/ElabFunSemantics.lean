/-
  Source semantics for a unit of int functions on the parser's Cabs tree.
  An expression can call a function whose definition has already started,
  including the one being defined. A call has its own store of parameters.
  There is no shared mutable state, so the calls in an expression are
  evaluated from left to right without loss of generality.
-/
import LCC.Cparser.ElabLoopSemantics

namespace LCC.Cparser.ElabProof.Functions

open Loops (Flow liftOutcome sequence repeatFrom close forBlock blockWith)

/-- A definition with parameters of type int and an int result. -/
structure Function where
  name : String
  params : List String
  body : statement

def param : parameter → Option String
  | .PARAM [.SpecType .Tint] (some x) .JUSTBASE [] _ => some x
  | _ => none

def paramList : List parameter → Option (List String)
  | [.PARAM [.SpecType .Tvoid] none .JUSTBASE [] _] => some []
  | ps => ps.mapM param

/-- The body has to be a block. Storage classes, inline, attributes,
    variable arguments and old-style parameters are not supported. -/
def function : definition → Option Function
  | .FUNDEF [.SpecType .Tint] (.Name f (.PROTO .JUSTBASE (ps, false)) [] _) [] (.BLOCK ss l) _ =>
      (paramList ps).map (⟨f, ·, .BLOCK ss l⟩)
  | _ => none

/-- Function definitions in source order, followed by main. -/
def split : List definition → Option (List Function × List statement)
  | [] => none
  | [d] => (sourceBody [d]).map ([], ·)
  | d :: ds => do
      let f ← function d
      let (fs, ss) ← split ds
      return (f :: fs, ss)

/-- No function is defined twice, and no parameter name is repeated. -/
def Distinct (fs : List Function) : Prop :=
  ("main" :: fs.map Function.name).Nodup ∧ ∀ f ∈ fs, f.params.Nodup

instance {fs} : Decidable (Distinct fs) := by unfold Distinct; infer_instance

def sourceUnit (src : List definition) : Option (List Function × List statement) := do
  let (fs, ss) ← split src
  if Distinct fs then return (fs, ss) else none

/-- Functions in scope, the most recent definition first. A function runs
    in the scope of its own definition, which includes the function itself. -/
abbrev Funs := List Function

def find : Funs → String → Option (Function × Funs)
  | [], _ => none
  | f :: G, x => if f.name = x then some (f, f :: G) else find G x

/-- Arguments and parameters must agree in number. -/
def bindParams (ρ : SourceStore) : List String → List Int32 → Option SourceStore
  | [], [] => some ρ
  | x :: xs, v :: vs => bindParams ((x, some v) :: ρ) xs vs
  | _, _ => none

abbrev Call := String → List Int32 → Option Int32

mutual
  /-- Integer expressions and direct calls. A local variable hides a
      function with the same name, and it cannot be called. -/
  def evalExpr (call : Call) (ρ : SourceStore) : expression → Option Int32
    | .CONSTANT (.CONST_INT s) => I32.repr <$> literal s
    | .VARIABLE x => sourceEnv ρ x
    | .UNARY op a => do sourceUnary op (← evalExpr call ρ a)
    | .BINARY op a b => do
        sourceBinary op (← evalExpr call ρ a) (fun _ => evalExpr call ρ b)
    | .QUESTION c a b => do
        if (← evalExpr call ρ c) == I32.zero then evalExpr call ρ b else evalExpr call ρ a
    | .CAST ([.SpecType .Tint], .JUSTBASE) (.SINGLE_INIT a) => evalExpr call ρ a
    | .CALL (.VARIABLE f) args =>
        if (ρ.lookup f).isSome then none else do call f (← evalArgs call ρ args)
    | _ => none
  termination_by e => sizeOf e
  decreasing_by all_goals simp_wf; omega

  def evalArgs (call : Call) (ρ : SourceStore) : List expression → Option (List Int32)
    | [] => some []
    | e :: es => do return (← evalExpr call ρ e) :: (← evalArgs call ρ es)
  termination_by es => sizeOf es
  decreasing_by all_goals simp_wf; omega
end

/-- Simple and compound assignments, increments and decrements of a
    declared variable, or an expression whose value is discarded. -/
def evalCore (call : Call) (ρ : SourceStore) : expression → Option SourceStore
  | .BINARY .ASSIGN (.VARIABLE x) rhs => do
      let v ← evalExpr call ρ rhs
      if (ρ.lookup x).isSome then return setName ρ x (some v) else none
  | e => do
      let _ ← evalExpr call ρ e
      return ρ

def evalComputation (call : Call) (ρ : SourceStore) (e : expression) : Option SourceStore :=
  evalCore call ρ (lowerComputation e)

/-- A variable is in scope in its own initializer, without a value. -/
def evalName (call : Call) (ρ : SourceStore) : init_name → Option SourceStore
  | .Init_name (.Name x .JUSTBASE [] _) .NO_INIT => some ((x, none) :: ρ)
  | .Init_name (.Name x .JUSTBASE [] _) (.SINGLE_INIT e) => do
      return (x, some (← evalExpr call ((x, none) :: ρ) e)) :: ρ
  | _ => none

def evalDecl (call : Call) (ρ : SourceStore) : definition → Option SourceStore
  | .DECDEF ([.SpecType .Tint], ns) _ => ns.foldlM (evalName call) ρ
  | _ => none

def runArm (call : Call) (ρ : SourceStore) : List ArmOp → Option Outcome
  | [] | .stop :: _ => some (.normal ρ)
  | .label _ :: ops | .fallback :: ops => runArm call ρ ops
  | .ret e :: _ => .returned <$> evalExpr call ρ e
  | .effect e :: ops => do runArm call (← evalComputation call ρ e) ops

def evalSwitch (call : Call) (ρ : SourceStore) (c : expression) (body : statement) :
    Option Outcome := do
  let v ← evalExpr call ρ c
  let ops ← armOps body
  runArm call ρ (selectArm v (defaultArm ops) ops)

def test (call : Call) (ρ : SourceStore) (a : expression) : Option Bool :=
  (evalExpr call ρ a).map (· != I32.zero)

def forTest (call : Call) (ρ : SourceStore) : Option expression → Option Bool
  | none => some true
  | some a => test call ρ a

def action (call : Call) (ρ : SourceStore) : Option expression → Option SourceStore
  | none => some ρ
  | some a => evalComputation call ρ a

/-- Statements that contain no other statement to run. -/
def evalSimple (call : Call) (ρ : SourceStore) : statement → Option Flow
  | .NOP _ => some (.normal ρ)
  | .COMPUTATION e _ => .normal <$> evalComputation call ρ e
  | .DEFINITION d => .normal <$> evalDecl call ρ d
  | .RETURN (some e) _ => .returned <$> evalExpr call ρ e
  | .SWITCH c b _ => liftOutcome <$> evalSwitch call ρ c b
  | .BREAK _ => some (.broken ρ)
  | .CONTINUE _ => some (.continued ρ)
  | _ => none

/-- Fuel bounds nesting and loop iterations in one activation. The calls
    made there all use the same function `call`. -/
def run (call : Call) : Nat → SourceStore → statement → Option Flow
  | 0, _, _ => none
  | n+1, ρ, s =>
    match s with
    | .BLOCK ss _ => close ρ (blockWith (run call n) ρ (expandDecls ss))
    | .If c a b l => do
        if ← test call ρ c then run call n ρ a else run call n ρ (b.getD (.NOP l))
    | .WHILE c b _ => do
        if ← test call ρ c then repeatFrom (← run call n ρ b) (fun σ => run call n σ s)
        else return .normal ρ
    | .DOWHILE c b _ => do
        repeatFrom (← run call n ρ b) fun σ => do
          if ← test call σ c then run call n σ s else return .normal σ
    | .FOR (some (.FC_DECL d)) c j b l =>
        close ρ (blockWith (run call n) ρ (expandDecls (forBlock d c j b l)))
    | .FOR i c j b l => do
        let σ ← match i with
          | some (.FC_EXP e) => evalComputation call ρ e
          | none => some ρ
          | some (.FC_DECL _) => none
        if ← forTest call σ c then
          repeatFrom (← run call n σ b) fun τ => do
            let τ' ← action call τ j
            run call n τ' (.FOR none c j b l)
        else return .normal σ
    | .NOP l => evalSimple call ρ (.NOP l)
    | .COMPUTATION e l => evalSimple call ρ (.COMPUTATION e l)
    | .DEFINITION d => evalSimple call ρ (.DEFINITION d)
    | .RETURN e l => evalSimple call ρ (.RETURN e l)
    | .SWITCH e b l => evalSimple call ρ (.SWITCH e b l)
    | .BREAK l => evalSimple call ρ (.BREAK l)
    | .CONTINUE l => evalSimple call ρ (.CONTINUE l)
    | _ => none

def runBlock (call : Call) (n : Nat) (ρ : SourceStore) (ss : List statement) : Option Flow :=
  blockWith (run call n) ρ ss

theorem runBlock_cons (call : Call) (n : Nat) (ρ : SourceStore) (s : statement)
    (ss : List statement) :
    runBlock call n ρ (s :: ss) = (run call n ρ s >>= fun o =>
      sequence o (fun τ => runBlock call n τ ss)) := rfl

theorem run_for (call : Call) (n : Nat) (ρ : SourceStore) (i c j : Option expression)
    (b : statement) (l : loc) :
    run call (n+1) ρ (.FOR (i.map for_clause.FC_EXP) c j b l) =
      (do let σ ← action call ρ i
          if ← forTest call σ c then
            repeatFrom (← run call n σ b) fun τ => do
              let τ' ← action call τ j
              run call n τ' (.FOR none c j b l)
          else return .normal σ) := by
  cases i <;> rfl

/-- A call gives a value only when the body returns one. Reaching the
    end of the body has no result, whether or not the caller uses it. -/
def returned : Flow → Option Int32
  | .returned v => some v
  | _ => none

def runFunction (call : Call) (n : Nat) (d : Function) (vs : List Int32) : Option Int32 := do
  let ρ ← bindParams [] d.params vs
  returned (← run call n ρ d.body)

/-- Each nested call lowers the budget by one. A callee can use the
    functions that are in scope at its own definition. -/
def invoke : Nat → Funs → Call
  | 0, _ => fun _ _ => none
  | n+1, G => fun f vs => do
      let (d, H) ← find G f
      runFunction (invoke n H) n d vs

/-- The value of main, which is zero at the end of its body. -/
def result : Flow → Option Int32
  | .returned v => some v
  | .normal _ => some I32.zero
  | .broken _ | .continued _ => none

/-- Two levels are for main's outer block and the implicit return. -/
def evalProgram : Nat → List definition → Option Int32
  | n+2, src => do
      let (fs, ss) ← sourceUnit src
      result (← runBlock (invoke (n+2) fs.reverse) n [] (expandDecls ss))
  | _, _ => none

end LCC.Cparser.ElabProof.Functions
