/-
  Unbounded natural semantics for units of int functions, on the Cabs tree
  as the parser built it. The rules do not mention the executable
  evaluator or a budget. They need no order between operands or arguments,
  since evaluating an expression with calls changes no variable.
-/
import LCC.Cparser.ElabFunSemantics
import LCC.Cparser.ElabLoopExec

namespace LCC.Cparser.ElabProof.Functions

open Loops (Flow liftOutcome close Exit Again Jump)

mutual
  /-- Values of integer expressions. In `short` the left operand of && or ||
      determines the result on its own. -/
  inductive Eval : Funs → SourceStore → expression → Int32 → Prop where
    | const : literal s = some n → Eval G ρ (.CONSTANT (.CONST_INT s)) (I32.repr n)
    | var : sourceEnv ρ x = some v → Eval G ρ (.VARIABLE x) v
    | unary : Eval G ρ a x → sourceUnary op x = some v → Eval G ρ (.UNARY op a) v
    | short : Eval G ρ a x → sourceBinary op x (fun _ => none) = some v →
        Eval G ρ (.BINARY op a b) v
    | binary : Eval G ρ a x → Eval G ρ b y → sourceBinary op x (fun _ => some y) = some v →
        Eval G ρ (.BINARY op a b) v
    | condTrue : Eval G ρ c x → x ≠ I32.zero → Eval G ρ a v → Eval G ρ (.QUESTION c a b) v
    | condFalse : Eval G ρ c I32.zero → Eval G ρ b v → Eval G ρ (.QUESTION c a b) v
    | cast : Eval G ρ a v →
        Eval G ρ (.CAST ([.SpecType .Tint], .JUSTBASE) (.SINGLE_INIT a)) v
    | call : ρ.lookup f = none → EvalArgs G ρ es vs → Invoke G f vs v →
        Eval G ρ (.CALL (.VARIABLE f) es) v

  inductive EvalArgs : Funs → SourceStore → List expression → List Int32 → Prop where
    | none : EvalArgs G ρ [] []
    | arg : Eval G ρ e v → EvalArgs G ρ es vs → EvalArgs G ρ (e :: es) (v :: vs)

  /-- The callee starts with its parameters only, in the scope of its own
      definition, and has to leave its body by a return with a value. -/
  inductive Invoke : Funs → String → List Int32 → Int32 → Prop where
    | body : find G f = some (d, H) → bindParams [] d.params vs = some ρ →
        Exec H ρ d.body (.returned v) → Invoke G f vs v

  /-- An expression statement: an assignment, in the form x = e for
      compound assignments and steps too, or a discarded value. -/
  inductive Compute : Funs → SourceStore → expression → SourceStore → Prop where
    | assign : lowerComputation e = .BINARY .ASSIGN (.VARIABLE x) a → Eval G ρ a v →
        (ρ.lookup x).isSome → Compute G ρ e (setName ρ x (some v))
    | value : Eval G ρ (lowerComputation e) v → Compute G ρ e ρ

  inductive Declare : Funs → SourceStore → List init_name → SourceStore → Prop where
    | last : Declare G ρ [] ρ
    | plain : Declare G ((x, .none) :: ρ) ns σ →
        Declare G ρ (.Init_name (.Name x .JUSTBASE [] l) .NO_INIT :: ns) σ
    | init : Eval G ((x, .none) :: ρ) e v → Declare G ((x, some v) :: ρ) ns σ →
        Declare G ρ (.Init_name (.Name x .JUSTBASE [] l) (.SINGLE_INIT e) :: ns) σ

  /-- Instructions of a switch body from the selected label on. -/
  inductive ExecArm : Funs → SourceStore → List ArmOp → Outcome → Prop where
    | endArm : ExecArm G ρ [] (.normal ρ)
    | stop : ExecArm G ρ (.stop :: ops) (.normal ρ)
    | label : ExecArm G ρ ops o → ExecArm G ρ (.label v :: ops) o
    | fallback : ExecArm G ρ ops o → ExecArm G ρ (.fallback :: ops) o
    | retArm : Eval G ρ e v → ExecArm G ρ (.ret e :: ops) (.returned v)
    | effect : Compute G ρ e σ → ExecArm G σ ops o → ExecArm G ρ (.effect e :: ops) o

  /-- The controlling expression of a for loop may be omitted. -/
  inductive ForTest : Funs → SourceStore → Option expression → Bool → Prop where
    | always : ForTest G ρ .none true
    | holds : Eval G ρ c v → ForTest G ρ (some c) (v != I32.zero)

  inductive Action : Funs → SourceStore → Option expression → SourceStore → Prop where
    | absent : Action G ρ .none ρ
    | present : Compute G ρ e σ → Action G ρ (some e) σ

  inductive Exec : Funs → SourceStore → statement → Flow → Prop where
    | nop : Exec G ρ (.NOP l) (.normal ρ)
    | computation : Compute G ρ e σ → Exec G ρ (.COMPUTATION e l) (.normal σ)
    | declaration : Declare G ρ ns σ →
        Exec G ρ (.DEFINITION (.DECDEF ([.SpecType .Tint], ns) l)) (.normal σ)
    | returnValue : Eval G ρ e v → Exec G ρ (.RETURN (some e) l) (.returned v)
    | switch : Eval G ρ c v → armOps b = some ops →
        ExecArm G ρ (selectArm v (defaultArm ops) ops) o →
        Exec G ρ (.SWITCH c b l) (liftOutcome o)
    | breakLoop : Exec G ρ (.BREAK l) (.broken ρ)
    | continueLoop : Exec G ρ (.CONTINUE l) (.continued ρ)
    | block : ExecList G ρ ss x → close ρ (some x) = some y → Exec G ρ (.BLOCK ss l) y
    | yes : Eval G ρ c v → v ≠ I32.zero → Exec G ρ a x → Exec G ρ (.If c a b l) x
    | no : Eval G ρ c I32.zero → Exec G ρ (b.getD (.NOP l)) x → Exec G ρ (.If c a b l) x
    | whileFalse : Eval G ρ c I32.zero → Exec G ρ (.WHILE c b l) (.normal ρ)
    | whileExit : Eval G ρ c v → v ≠ I32.zero → Exec G ρ b x → Exit x y →
        Exec G ρ (.WHILE c b l) y
    | whileAgain : Eval G ρ c v → v ≠ I32.zero → Exec G ρ b x → Again x σ →
        Exec G σ (.WHILE c b l) y → Exec G ρ (.WHILE c b l) y
    | doExit : Exec G ρ b x → Exit x y → Exec G ρ (.DOWHILE c b l) y
    | doFalse : Exec G ρ b x → Again x σ → Eval G σ c I32.zero →
        Exec G ρ (.DOWHILE c b l) (.normal σ)
    | doAgain : Exec G ρ b x → Again x σ → Eval G σ c v → v ≠ I32.zero →
        Exec G σ (.DOWHILE c b l) y → Exec G ρ (.DOWHILE c b l) y
    | forFalse : Action G ρ i σ → ForTest G σ c false →
        Exec G ρ (.FOR (i.map for_clause.FC_EXP) c j b l) (.normal σ)
    | forExit : Action G ρ i σ → ForTest G σ c true → Exec G σ b x →
        Exit x y → Exec G ρ (.FOR (i.map for_clause.FC_EXP) c j b l) y
    | forAgain : Action G ρ i σ → ForTest G σ c true → Exec G σ b x →
        Again x τ → Action G τ j ν → Exec G ν (.FOR .none c j b l) y →
        Exec G ρ (.FOR (i.map for_clause.FC_EXP) c j b l) y
    | forDecl : Declare G ρ ns σ → Exec G σ (.FOR .none c j b l) x →
        close ρ (some x) = some y →
        Exec G ρ (.FOR (some (.FC_DECL (.DECDEF ([.SpecType .Tint], ns) k))) c j b l) y

  inductive ExecList : Funs → SourceStore → List statement → Flow → Prop where
    | nil : ExecList G ρ [] (.normal ρ)
    | cons : Exec G ρ s (.normal σ) → ExecList G σ ss x → ExecList G ρ (s :: ss) x
    | jump : Exec G ρ s x → Jump x → ExecList G ρ (s :: ss) x
end

/-- Every function of the unit is in scope in main, which starts with no
    variables. Reaching the end of main yields zero. -/
inductive Terminates (src : List definition) (v : Int32) : Prop where
  | main {fs ss x} : sourceUnit src = some (fs, ss) → ExecList fs.reverse [] ss x →
      result x = some v → Terminates src v

end LCC.Cparser.ElabProof.Functions
