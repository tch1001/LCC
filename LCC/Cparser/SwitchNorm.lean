/-
  LCC — Lean C Compiler
  Pure/state-threaded port of cparser/SwitchNorm.ml.

  Switch normalization is a C-to-C pass.  The OCaml implementation keeps
  the unstructured-switch flag and generated-label counter in global refs and
  uses assertions for impossible malformed switch bodies.  Lean threads the
  label counter explicitly, reports unsupported switches through Diagnostics,
  and uses bounded structural traversals with total fallback behavior for the
  assertion-only cases.
-/
import LCC.Cparser.C
import LCC.Cparser.Cutil
import LCC.Cparser.Diagnostics

namespace LCC.Cparser.SwitchNorm

open LCC.C
open LCC.Cparser
open LCC.Cparser.Cutil
open LCC.Cparser.Diagnostics

/-! ## Switch fragments -/

inductive switchlabel : Type where
  | Case (e : exp) (n : Int)
  | Default
deriving Repr, BEq

inductive switchbody : Type where
  | Label (l : switchlabel) (loc : location)
  | Stmt (s : stmt)
deriving Repr

private def flattenSwitchFuel : Nat → List stmt → List switchbody
  | 0, _ => []
  | fuel + 1, [] => []
  | fuel + 1, s :: rest =>
      match s.sdesc with
      | .Sseq s1 s2 => flattenSwitchFuel fuel (s1 :: s2 :: rest)
      | .Slabeled (.Scase e n) s1 =>
          .Label (.Case e n) s.sloc :: flattenSwitchFuel fuel (s1 :: rest)
      | .Slabeled .Sdefault s1 =>
          .Label .Default s.sloc :: flattenSwitchFuel fuel (s1 :: rest)
      | .Slabeled (.Slabel label) s1 =>
          .Stmt ⟨.Slabeled (.Slabel label) sskip, s.sloc⟩ ::
            flattenSwitchFuel fuel (s1 :: rest)
      | _ => .Stmt s :: flattenSwitchFuel fuel rest

private def flattenSwitch (body : stmt) : List switchbody :=
  flattenSwitchFuel 10000 [body]

private def groupSwitch : List switchbody → stmt × List (switchlabel × location × stmt)
  | [] => (sskip, [])
  | .Label sw loc :: rest =>
      let (first, cases) := groupSwitch rest
      (sskip, (sw, loc, first) :: cases)
  | .Stmt s :: rest =>
      let (first, cases) := groupSwitch rest
      (sseq s.sloc s first, cases)

private def labelOfSwitchLabel : switchlabel → slabel
  | .Case e n => .Scase e n
  | .Default => .Sdefault

private def makeSLabeled (item : switchlabel × location × stmt) : stmt :=
  let (l, loc, s) := item
  ⟨.Slabeled (labelOfSwitchLabel l) s, loc⟩

private def makeSequence (sl : List stmt) : stmt :=
  sl.foldr (fun s acc => sseq LCC.Cparser.Cutil.no_loc s acc) sskip

private def makeNormalizedSwitch (e : exp)
    (cases : List (switchlabel × location × stmt)) : stmt_desc :=
  .Sswitch e (makeSequence (cases.map makeSLabeled))

private def allCasesFuel : Nat → List switchlabel → stmt → List switchlabel
  | 0, acc, _ => acc
  | fuel + 1, acc, s =>
      match s.sdesc with
      | .Sseq s1 s2 => allCasesFuel fuel (allCasesFuel fuel acc s1) s2
      | .Sif _ s1 s2 => allCasesFuel fuel (allCasesFuel fuel acc s1) s2
      | .Swhile _ s1 => allCasesFuel fuel acc s1
      | .Sdowhile s1 _ => allCasesFuel fuel acc s1
      | .Sfor s1 _ s2 s3 =>
          allCasesFuel fuel (allCasesFuel fuel (allCasesFuel fuel acc s1) s2) s3
      | .Sswitch _ _ => acc
      | .Slabeled (.Scase e n) s1 => allCasesFuel fuel (.Case e n :: acc) s1
      | .Slabeled .Sdefault s1 => allCasesFuel fuel (.Default :: acc) s1
      | .Slabeled (.Slabel _) s1 => allCasesFuel fuel acc s1
      | .Sblock _ => acc
      | _ => acc

private def allCases (s : stmt) : List switchlabel :=
  (allCasesFuel 10000 [] s).reverse

private def findLabel (table : List (switchlabel × String))
    (sw : switchlabel) : Option String :=
  (table.find? (fun (candidate, _) => candidate == sw)).map (·.2)

private def substituteLabel (table : List (switchlabel × String)) : slabel → slabel
  | .Scase e n =>
      match findLabel table (.Case e n) with
      | some lbl => .Slabel lbl
      | none => .Scase e n
  | .Sdefault =>
      match findLabel table .Default with
      | some lbl => .Slabel lbl
      | none => .Sdefault
  | .Slabel lbl => .Slabel lbl

private def substituteCasesFuel : Nat → List (switchlabel × String) → String → Bool → stmt → stmt
  | 0, _, _, _, s => s
  | fuel + 1, table, endLabel, inLoop, s =>
      let desc := match s.sdesc with
        | .Sseq s1 s2 =>
            .Sseq (substituteCasesFuel fuel table endLabel inLoop s1)
              (substituteCasesFuel fuel table endLabel inLoop s2)
        | .Sif e s1 s2 =>
            .Sif e (substituteCasesFuel fuel table endLabel inLoop s1)
              (substituteCasesFuel fuel table endLabel inLoop s2)
        | .Swhile e s1 =>
            .Swhile e (substituteCasesFuel fuel table endLabel true s1)
        | .Sdowhile s1 e =>
            .Sdowhile (substituteCasesFuel fuel table endLabel true s1) e
        | .Sfor s1 e s2 s3 =>
            .Sfor (substituteCasesFuel fuel table endLabel inLoop s1) e
              (substituteCasesFuel fuel table endLabel inLoop s2)
              (substituteCasesFuel fuel table endLabel true s3)
        | .Sbreak => if inLoop then .Sbreak else .Sgoto endLabel
        | .Slabeled l s1 =>
            .Slabeled (substituteLabel table l)
              (substituteCasesFuel fuel table endLabel inLoop s1)
        | .Sblock _ => s.sdesc
        | sd => sd
      ⟨desc, s.sloc⟩

private def substituteCases (table : List (switchlabel × String))
    (body : stmt) (endLabel : String) : stmt :=
  substituteCasesFuel 10000 table endLabel false body

private def isSkipOrDebugFuel : Nat → stmt → Bool
  | 0, _ => false
  | fuel + 1, s =>
      match s.sdesc with
      | .Sseq a b => isSkipOrDebugFuel fuel a && isSkipOrDebugFuel fuel b
      | .Sskip => true
      | _ => is_debug_stmt s

private def isSkipOrDebug (s : stmt) : Bool :=
  isSkipOrDebugFuel 10000 s

/-! ## Label state and transformation -/

structure LabelState where
  next : Nat := 0
deriving Repr, Inhabited

abbrev SwitchM (α : Type) := StateT LabelState Diagnostics.Diag α

private def runSwitchM (action : SwitchM α) : Diagnostics.Diag α :=
  (action {}).map (·.1)

private def liftDiag (action : Diagnostics.Diag α) : SwitchM α :=
  fun state => do
    let value ← action
    pure (value, state)

private def genLabel : SwitchM String := do
  let state ← get
  let next := state.next + 1
  set ({ next := next } : LabelState)
  return s!"@{next}"

private def normalizeSwitch (supportUnstructured : Bool) (loc : location)
    (e : exp) (body : stmt) : SwitchM stmt_desc := do
  let (init, cases) := groupSwitch (flattenSwitch body)
  let allcases := allCases body
  if isSkipOrDebug init && cases.length == allcases.length then
    return makeNormalizedSwitch e cases
  else
    if !supportUnstructured then
      liftDiag (Diagnostics.error loc
        "unsupported feature: non-structured 'switch' statement (consider adding option [-funstructured-switch])")
    let caseTable ← allcases.mapM (fun sw => do
      let label ← genLabel
      return (sw, label))
    let endLabel ← genLabel
    let newBody := substituteCases caseTable body endLabel
    let gotoCase (item : switchlabel × String) : switchlabel × location × stmt :=
      let (sw, label) := item
      (sw, LCC.Cparser.Cutil.no_loc,
        ⟨.Sgoto label, LCC.Cparser.Cutil.no_loc⟩)
    let caseTable' :=
      if caseTable.any (fun (sw, _) => sw == .Default) then caseTable
      else (.Default, endLabel) :: caseTable
    let switchStmt : stmt :=
      ⟨makeNormalizedSwitch e (caseTable'.map gotoCase), loc⟩
    let endStmt : stmt :=
      ⟨.Slabeled (.Slabel endLabel) sskip, LCC.Cparser.Cutil.no_loc⟩
    return .Sseq switchStmt
      (sseq LCC.Cparser.Cutil.no_loc newBody endStmt)

private def transformStmt (supportUnstructured : Bool) : stmt → SwitchM stmt
  | ⟨.Sseq s1 s2, loc⟩ => do
      return ⟨.Sseq (← transformStmt supportUnstructured s1)
        (← transformStmt supportUnstructured s2), loc⟩
  | ⟨.Sif e s1 s2, loc⟩ => do
      return ⟨.Sif e (← transformStmt supportUnstructured s1)
        (← transformStmt supportUnstructured s2), loc⟩
  | ⟨.Swhile e s1, loc⟩ =>
      return ⟨.Swhile e (← transformStmt supportUnstructured s1), loc⟩
  | ⟨.Sdowhile s1 e, loc⟩ =>
      return ⟨.Sdowhile (← transformStmt supportUnstructured s1) e, loc⟩
  | ⟨.Sfor s1 e s2 s3, loc⟩ => do
      return ⟨.Sfor (← transformStmt supportUnstructured s1) e
        (← transformStmt supportUnstructured s2)
        (← transformStmt supportUnstructured s3), loc⟩
  | ⟨.Sswitch e s1, loc⟩ => do
      let body ← transformStmt supportUnstructured s1
      return ⟨(← normalizeSwitch supportUnstructured loc e body), loc⟩
  | ⟨.Slabeled l s1, loc⟩ =>
      return ⟨.Slabeled l (← transformStmt supportUnstructured s1), loc⟩
  | ⟨.Sblock sl, loc⟩ =>
      return ⟨.Sblock (← sl.mapM (transformStmt supportUnstructured)), loc⟩
  | s => return s

private def transformFundef (supportUnstructured : Bool) (f : fundef) : SwitchM fundef := do
  return { f with fd_body := ← transformStmt supportUnstructured f.fd_body }

private def transformGlobal (supportUnstructured : Bool) : globdecl → SwitchM globdecl
  | ⟨.Gfundef f, loc⟩ => do
      let f' ← transformFundef supportUnstructured f
      return ⟨.Gfundef f', loc⟩
  | g => return g

private def transformProgram (supportUnstructured : Bool) : List globdecl →
    SwitchM (List globdecl)
  | [] => return []
  | g :: rest => do
      let g' ← transformGlobal supportUnstructured g
      let rest' ← transformProgram supportUnstructured rest
      return g' :: rest'

/-! ## Entry point -/

def program (unstructured : Bool) (p : List globdecl) :
    Diagnostics.Diag (List globdecl) :=
  runSwitchM (transformProgram unstructured p)

end LCC.Cparser.SwitchNorm
