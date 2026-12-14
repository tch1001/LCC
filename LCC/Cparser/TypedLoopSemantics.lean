/-
  Structured loops with pre-Unblock statement blocks. The same fuel is
  available to every sibling. Statement depth and loop iterations consume
  fuel. Exhaustion and undefined operations never produce an observation.
-/
import LCC.Cfrontend.C2CLoopSemantics

namespace LCC.Cparser.CSemantics.TypedLoops
open Loops

/-- The enclosing continuation sees a normal store only. A break, continue
    or return bypasses the remaining siblings unchanged. -/
def blockWith (f : Store → C.stmt → Option Flow) (ρ : Store) : List C.stmt → Option Flow
  | [] => some (.normal ρ)
  | s :: ss => do sequence (← f ρ s) (fun σ => blockWith f σ ss)

/-- Pre-hoisting typed semantics. As in CSemantics, globally fresh stamps
    identify locations and a repeated entry of a declaration is unsupported.
    For-loop declarations are in an enclosing block inserted by Elab. -/
def run : Nat → Store → C.stmt → Option Flow
  | 0, _, _ => none
  | n+1, ρ, s =>
    match s with
    | .mk (.Sblock ss) _ => blockWith (run n) ρ ss
    | .mk .Sbreak _ => some (.broken ρ)
    | .mk .Scontinue _ => some (.continued ρ)
    | .mk (.Sseq s t) _ => do
        sequence (← run n ρ s) (fun σ => run n σ t)
    | .mk (.Sif a t f) _ => do
        if ← test ρ a then run n ρ t else run n ρ f
    | .mk (.Swhile a b) _ => do
        if ← test ρ a then repeatFrom (← run n ρ b) (fun σ => run n σ s)
        else return .normal ρ
    | .mk (.Sdowhile b a) _ => do
        repeatFrom (← run n ρ b) fun σ => do
          if ← test σ a then run n σ s else return .normal σ
    | .mk (.Sfor i a j b) loc => do
        let σ ← action ρ i
        if ← test σ a then
          repeatFrom (← run n σ b) fun τ => do
            let τ' ← action τ j
            run n τ' (.mk (.Sfor (.mk .Sskip loc) a j b) loc)
        else return .normal σ
    | _ => (evalStmt ρ s).map liftOutcome

def runBlock (n : Nat) (ρ : Store) (ss : List C.stmt) : Option Flow :=
  blockWith (run n) ρ ss

@[simp] theorem runBlock_nil (n : Nat) (ρ : Store) :
    runBlock n ρ [] = some (.normal ρ) := rfl

theorem runBlock_cons (n : Nat) (ρ : Store) (s : C.stmt) (ss : List C.stmt) :
    runBlock n ρ (s :: ss) =
      (run n ρ s >>= fun o => sequence o (fun σ => runBlock n σ ss)) := rfl

theorem run_block (n : Nat) (ρ : Store) (ss : List C.stmt) (loc : C.location) :
    run (n+1) ρ ⟨.Sblock ss, loc⟩ = runBlock n ρ ss := rfl

def runMain (n : Nat) (f : C.fundef) : Option Int32 := do
  guard (f.fd_name.name == "main" && f.fd_storage == .Storage_default &&
    !f.fd_inline && f.fd_attrib.isEmpty && f.fd_params.isEmpty && !f.fd_vararg)
  let .TInt .IInt [] := f.fd_ret | none
  let ρ ← f.fd_locals.foldlM enterLocal []
  let .returned v ← run n ρ f.fd_body | none
  return v

def runProgram (n : Nat) (p : C.program) : Option Int32 := do
  let [f] ← findMain p | none
  runMain n f

end LCC.Cparser.CSemantics.TypedLoops
