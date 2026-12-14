/-
  Bounded observation of structured loops on the parser's Cabs tree.
  The store is a lexical stack of source names. The evaluator does not
  inspect the elaborated tree or read the compiler's stamp allocator.
-/
import LCC.Cparser.ElabProof

namespace LCC.Cparser.ElabProof.Loops

inductive Flow where
  | normal (ρ : SourceStore)
  | broken (ρ : SourceStore)
  | continued (ρ : SourceStore)
  | returned (v : Int32)
  deriving Repr, DecidableEq

def liftOutcome : Outcome → Flow
  | .normal ρ => .normal ρ
  | .returned v => .returned v

def sequence (o : Flow) (k : SourceStore → Option Flow) : Option Flow :=
  match o with
  | .normal ρ => k ρ
  | x => some x

/-- Consume the nearest break and continue. For a for loop the
    continuation performs the increment before testing again. -/
def repeatFrom (o : Flow) (k : SourceStore → Option Flow) : Option Flow :=
  match o with
  | .normal ρ | .continued ρ => k ρ
  | .broken ρ => some (.normal ρ)
  | .returned v => some (.returned v)

/-- Restore the lexical environment on every path out of the block,
    including jumps. Writes to enclosing locals are retained. -/
def close (initial : SourceStore) : Option Flow → Option Flow
  | some (.normal ρ) => some (.normal (ρ.drop (ρ.length - initial.length)))
  | some (.broken ρ) => some (.broken (ρ.drop (ρ.length - initial.length)))
  | some (.continued ρ) => some (.continued (ρ.drop (ρ.length - initial.length)))
  | other => other

def test (ρ : SourceStore) (a : expression) : Option Bool :=
  (evalExpr (sourceEnv ρ) a).map (· != I32.zero)

def forTest (ρ : SourceStore) : Option expression → Option Bool
  | none => some true
  | some a => test ρ a

def action (ρ : SourceStore) : Option expression → Option SourceStore
  | none => some ρ
  | some a => evalComputation ρ a

def forBlock (d : definition) (c j : Option expression) (b : statement) (l : loc) :
    List statement :=
  [.DEFINITION d, .FOR none c j b l]

def blockWith (f : SourceStore → statement → Option Flow) (ρ : SourceStore) :
    List statement → Option Flow
  | [] => some (.normal ρ)
  | s :: ss => do sequence (← f ρ s) (fun σ => blockWith f σ ss)

/-- C99 gives the for initializer its own scope covering the test,
    increment and body. Reading a declaration group is left to right.
    Fuel bounds derivation height, so siblings share one budget. -/
def run : Nat → SourceStore → statement → Option Flow
  | 0, _, _ => none
  | n+1, ρ, s =>
    match s with
    | .BREAK _ => some (.broken ρ)
    | .CONTINUE _ => some (.continued ρ)
    | .BLOCK ss _ => close ρ (blockWith (run n) ρ (expandDecls ss))
    | .If c a b l => do
        if ← test ρ c then run n ρ a else run n ρ (b.getD (.NOP l))
    | .WHILE c b _ => do
        if ← test ρ c then repeatFrom (← run n ρ b) (fun σ => run n σ s)
        else return .normal ρ
    | .DOWHILE c b _ => do
        repeatFrom (← run n ρ b) fun σ => do
          if ← test σ c then run n σ s else return .normal σ
    | .FOR (some (.FC_DECL d)) c j b l =>
        close ρ (blockWith (run n) ρ (expandDecls (forBlock d c j b l)))
    | .FOR i c j b l => do
        let σ ← match i with
          | some (.FC_EXP e) => evalComputation ρ e
          | none => some ρ
          | some (.FC_DECL _) => none
        if ← forTest σ c then
          repeatFrom (← run n σ b) fun τ => do
            let τ' ← action τ j
            run n τ' (.FOR none c j b l)
        else return .normal σ
    | _ => (ElabProof.evalStmt ρ s).map liftOutcome

def runBlock (n : Nat) (ρ : SourceStore) (ss : List statement) : Option Flow :=
  blockWith (run n) ρ ss

theorem runBlock_cons (n : Nat) (ρ : SourceStore) (s : statement) (ss : List statement) :
    runBlock n ρ (s :: ss) = (run n ρ s >>= fun o =>
      sequence o (fun τ => runBlock n τ ss)) := rfl

theorem run_for (n : Nat) (ρ : SourceStore) (i c j : Option expression) (b : statement)
    (l : loc) :
    run (n+1) ρ (.FOR (i.map for_clause.FC_EXP) c j b l) =
      (do let σ ← action ρ i
          if ← forTest σ c then
            repeatFrom (← run n σ b) fun τ => do
              let τ' ← action τ j
              run n τ' (.FOR none c j b l)
          else return .normal σ) := by
  cases i <;> rfl

/-- Main's outer block and the continuation for the implicit return
    require two levels. Falling off the end returns zero. -/
def evalProgram : Nat → List definition → Option Int32
  | n+2, src => do
      let ss ← sourceBody src
      match ← runBlock n [] (expandDecls ss) with
      | .returned v => some v
      | .normal _ => some I32.zero
      | .broken _ | .continued _ => none
  | _, _ => none

end LCC.Cparser.ElabProof.Loops
