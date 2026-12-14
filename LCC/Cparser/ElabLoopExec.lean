/-
  Unbounded natural semantics on the parser's Cabs tree. These rules
  preserve declaration groups and for declarations exactly as parsed.
  No rule refers to the executable loop evaluator or a depth budget.
-/
import LCC.Cparser.ElabLoopSemantics

namespace LCC.Cparser.ElabProof.Loops

/-- The loop handles a break locally and propagates a return. -/
inductive Exit : Flow → Flow → Prop where
  | broken : Exit (.broken σ) (.normal σ)
  | returned : Exit (.returned v) (.returned v)

/-- Either of these exits from a body takes the back edge. -/
inductive Again : Flow → SourceStore → Prop where
  | normal : Again (.normal σ) σ
  | continued : Again (.continued σ) σ

/-- All three jumps bypass later statements in the same block. -/
inductive Jump : Flow → Prop where
  | broken : Jump (.broken σ)
  | continued : Jump (.continued σ)
  | returned : Jump (.returned v)

mutual
  inductive Exec : SourceStore → statement → Flow → Prop where
    | nop : Exec ρ (.NOP l) (.normal ρ)
    | computation : evalComputation ρ e = some σ → Exec ρ (.COMPUTATION e l) (.normal σ)
    | declaration : evalDecl ρ d = some σ → Exec ρ (.DEFINITION d) (.normal σ)
    | returnValue : evalExpr (sourceEnv ρ) e = some v → Exec ρ (.RETURN (some e) l) (.returned v)
    | switch : evalSwitch ρ e b = some o → Exec ρ (.SWITCH e b l) (liftOutcome o)
    | breakLoop : Exec ρ (.BREAK l) (.broken ρ)
    | continueLoop : Exec ρ (.CONTINUE l) (.continued ρ)
    | block : ExecList ρ ss x → close ρ (some x) = some y → Exec ρ (.BLOCK ss l) y
    | yes : test ρ c = some true → Exec ρ a x → Exec ρ (.If c a b l) x
    | no : test ρ c = some false → Exec ρ (b.getD (.NOP l)) x → Exec ρ (.If c a b l) x
    | whileFalse : test ρ c = some false → Exec ρ (.WHILE c b l) (.normal ρ)
    | whileExit : test ρ c = some true → Exec ρ b x → Exit x y → Exec ρ (.WHILE c b l) y
    | whileAgain : test ρ c = some true → Exec ρ b x → Again x σ →
        Exec σ (.WHILE c b l) y → Exec ρ (.WHILE c b l) y
    | doExit : Exec ρ b x → Exit x y → Exec ρ (.DOWHILE c b l) y
    | doFalse : Exec ρ b x → Again x σ → test σ c = some false →
        Exec ρ (.DOWHILE c b l) (.normal σ)
    | doAgain : Exec ρ b x → Again x σ → test σ c = some true →
        Exec σ (.DOWHILE c b l) y → Exec ρ (.DOWHILE c b l) y
    | forFalse : action ρ i = some σ → forTest σ c = some false →
        Exec ρ (.FOR (i.map for_clause.FC_EXP) c j b l) (.normal σ)
    | forExit : action ρ i = some σ → forTest σ c = some true → Exec σ b x →
        Exit x y → Exec ρ (.FOR (i.map for_clause.FC_EXP) c j b l) y
    | forAgain : action ρ i = some σ → forTest σ c = some true → Exec σ b x →
        Again x τ → action τ j = some ν → Exec ν (.FOR none c j b l) y →
        Exec ρ (.FOR (i.map for_clause.FC_EXP) c j b l) y
    | forDecl : evalDecl ρ d = some σ → Exec σ (.FOR none c j b l) x →
        close ρ (some x) = some y → Exec ρ (.FOR (some (.FC_DECL d)) c j b l) y

  inductive ExecList : SourceStore → List statement → Flow → Prop where
    | nil : ExecList ρ [] (.normal ρ)
    | cons : Exec ρ s (.normal σ) → ExecList σ ss x → ExecList ρ (s :: ss) x
    | jump : Exec ρ s x → Jump x → ExecList ρ (s :: ss) x
end

/-- Reaching the end of main yields zero. A jump outside a loop is
    never a successful observation. -/
inductive Terminates (src : List definition) : Int32 → Prop where
  | returned : sourceBody src = some ss → ExecList [] ss (.returned v) → Terminates src v
  | implicit : sourceBody src = some ss → ExecList [] ss (.normal σ) → Terminates src I32.zero

end LCC.Cparser.ElabProof.Loops
