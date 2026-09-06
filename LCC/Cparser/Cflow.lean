/-
  LCC — Lean C Compiler
  Port of `cparser/Cflow.ml` (CompCert's unverified C control-flow
  analysis).

  The OCaml module asks `Ceval`, `Env`, and `Cutil` for constant-expression,
  type-unrolling, and attribute facts.  Those services are explicit hooks in
  `Config` here, so this module remains independent of the parallel OC-1
  Cutil/Ceval work while preserving the analysis itself.
-/
import LCC.Cparser.C

namespace LCC.Cparser.Cflow

open LCC.C

/-! ## Finite label sets -/

abbrev LabelSet := List String

private def setMem (x : String) (s : LabelSet) : Bool :=
  s.any (fun y => x == y)

private def setAdd (x : String) (s : LabelSet) : LabelSet :=
  if setMem x s then s else x :: s

private def setUnion (s t : LabelSet) : LabelSet :=
  s.foldl (fun acc x => setAdd x acc) t

private def setSubset (s t : LabelSet) : Bool :=
  s.all (fun x => setMem x t)

private def setEmpty : LabelSet := []

private def setSingleton (x : String) : LabelSet := [x]

/-! ## Analysis inputs and flow domain -/

/-- Hooks for the OCaml services used by `Cflow.ml`.

`integerExpr` returns a known integer value for an expression, while
`unrollType` expands a named type when the caller has enough environment
information. Returning `none` deliberately means "unknown". -/
structure Config where
  integerExpr : exp → Option Int := fun _ => none
  unrollType : typ → Option typ := fun _ => none
  noreturnFunctions : List String :=
    ["longjmp", "exit", "_exit", "abort", "_Exit", "quick_exit",
     "thrd_exit", "__builtin_unreachable"]

def defaultConfig : Config := {}

/-- Possible ways to enter a statement. -/
structure Inflow where
  inormal : Bool
  iswitch : Bool
  igoto : LabelSet
deriving Repr, DecidableEq

/-- Possible ways to leave a statement. -/
structure Outflow where
  onormal : Bool
  obreak : Bool
  ocontinue : Bool
  oreturn : Bool
  ogoto : LabelSet
deriving Repr, DecidableEq

abbrev Flow := Inflow → Outflow

/-- Least upper bound of two possible outflows. -/
def join (o1 o2 : Outflow) : Outflow :=
  { onormal := o1.onormal || o2.onormal
    obreak := o1.obreak || o2.obreak
    ocontinue := o1.ocontinue || o2.ocontinue
    oreturn := o1.oreturn || o2.oreturn
    ogoto := setUnion o1.ogoto o2.ogoto }

def normal : Flow := fun i =>
  { onormal := i.inormal, obreak := false, ocontinue := false,
    oreturn := false, ogoto := setEmpty }

def breakFlow : Flow := fun i =>
  { onormal := false, obreak := i.inormal, ocontinue := false,
    oreturn := false, ogoto := setEmpty }

def continueFlow : Flow := fun i =>
  { onormal := false, obreak := false, ocontinue := i.inormal,
    oreturn := false, ogoto := setEmpty }

def returnFlow : Flow := fun i =>
  { onormal := false, obreak := false, ocontinue := false,
    oreturn := i.inormal, ogoto := setEmpty }

def gotoFlow (label : String) : Flow := fun i =>
  { onormal := false, obreak := false, ocontinue := false,
    oreturn := false,
    ogoto := if i.inormal then setSingleton label else setEmpty }

def noflow : Flow := fun _ =>
  { onormal := false, obreak := false, ocontinue := false,
    oreturn := false, ogoto := setEmpty }

/-! ## Flow combinators -/

def seq (s1 s2 : Flow) : Flow := fun i =>
  let o1 := s1 i
  let o2 := s2 { i with inormal := o1.onormal }
  { onormal := o2.onormal
    obreak := o1.obreak || o2.obreak
    ocontinue := o1.ocontinue || o2.ocontinue
    oreturn := o1.oreturn || o2.oreturn
    ogoto := setUnion o1.ogoto o2.ogoto }

def either (s1 s2 : Flow) : Flow := fun i => join (s1 i) (s2 i)

private def resolveTest (cfg : Config) (e : exp) : Option Bool :=
  (cfg.integerExpr e).map (fun n => n != 0)

def ifFlow (cfg : Config) (e : exp) (s1 s2 : Flow) : Flow :=
  match resolveTest cfg e with
  | some true => s1
  | some false => s2
  | none => either s1 s2

def catchContinue (s : Flow) : Flow := fun i =>
  let o := s i
  { o with onormal := o.onormal || o.ocontinue, ocontinue := false }

def catchBreak (s : Flow) : Flow := fun i =>
  let o := s i
  { o with onormal := o.onormal || o.obreak, obreak := false }

def labelFlow (label : String) (s : Flow) : Flow := fun i =>
  s { i with inormal := i.inormal || setMem label i.igoto }

def caseFlow (s : Flow) : Flow := fun i =>
  s { i with inormal := i.inormal || i.iswitch }

def switchFlow (s : Flow) : Flow := fun i =>
  s { i with inormal := false, iswitch := i.inormal }

/-- Flow of an infinite loop.  The special first-iteration case is the same
    corner case handled by CompCert's OCaml implementation. -/
def loopFlow (s : Flow) : Flow := fun i =>
  let o := s i
  if o.onormal && !i.inormal then
    s { i with inormal := true }
  else
    { o with onormal := false }

/-! ## C-level facts supplied by the frontend -/

private def customAttributes (names : List String) : attributes →
    List (List attr_arg)
  | [] => []
  | .Attr name args :: rest =>
      if names.any (fun x => x == name) then
        args :: customAttributes names rest
      else
        customAttributes names rest
  | _ :: rest => customAttributes names rest

private def functionAttributesFuel (cfg : Config) : Nat → typ → attributes
  | 0, _ => []
  | _ + 1, .TFun _ _ _ a => a
  | fuel + 1, .TPtr t _ => functionAttributesFuel cfg fuel t
  | fuel + 1, .TNamed id a =>
      match cfg.unrollType (.TNamed id a) with
      | some t' => functionAttributesFuel cfg fuel t'
      | none => []
  | _, _ => []

private def functionAttributes (cfg : Config) (t : typ) : attributes :=
  functionAttributesFuel cfg 10000 t

private def isCallToFun (fn : exp) (name : String) : Bool :=
  match fn.edesc with
  | .EVar id => id.name == name
  | _ => false

private def hasNoReturnAttribute (a : attributes) : Bool :=
  !(customAttributes ["noreturn", "__noreturn__"] a).isEmpty

/-! ## Structural analysis -/

mutual

private def containsDefault : stmt → Bool
  | .mk .Sskip _ => false
  | .mk (.Sdo _) _ => false
  | .mk (.Sseq s1 s2) _ => containsDefault s1 || containsDefault s2
  | .mk (.Sif _ s1 s2) _ => containsDefault s1 || containsDefault s2
  | .mk (.Swhile _ s) _ => containsDefault s
  | .mk (.Sdowhile s _) _ => containsDefault s
  | .mk (.Sfor s1 _ s2 s3) _ =>
      containsDefault s1 || containsDefault s2 || containsDefault s3
  | .mk .Sbreak _ | .mk .Scontinue _ | .mk (.Sgoto _) _ => false
  | .mk (.Sswitch _ _) _ => false
  | .mk (.Slabeled .Sdefault _) _ => true
  | .mk (.Slabeled _ s) _ => containsDefault s
  | .mk (.Sreturn _) _ | .mk (.Sdecl _) _ | .mk (.Sasm ..) _ => false
  | .mk (.Sblock sl) _ => containsDefaultList sl

private def containsDefaultList : List stmt → Bool
  | [] => false
  | s :: rest => containsDefault s || containsDefaultList rest

end

private def statementFuel : stmt → Nat
  | .mk (.Slabeled _ s) _ => 1 + statementFuel s
  | .mk (.Sseq s1 s2) _ => 1 + statementFuel s1 + statementFuel s2
  | .mk (.Sif _ s1 s2) _ => 1 + statementFuel s1 + statementFuel s2
  | .mk (.Swhile _ s) _ | .mk (.Sdowhile s _) _ => 1 + statementFuel s
  | .mk (.Sfor s1 _ s2 s3) _ =>
      1 + statementFuel s1 + statementFuel s2 + statementFuel s3
  | .mk (.Sswitch _ s) _ => 1 + statementFuel s
  | .mk (.Sblock sl) _ =>
      1 + sl.foldl (fun n s => n + statementFuel s) 0
  | _ => 1

mutual

private def outcomesFuel : Nat → Config → stmt → Flow
  | 0, _, _ => noflow
  | fuel + 1, cfg, s => match s.sdesc with
      | .Sskip => normal
      | .Sdo e =>
          match e.edesc with
          | .ECall fn _ =>
              let attrNoReturn := hasNoReturnAttribute
                (functionAttributes cfg fn.etyp)
              let stdNoReturn := cfg.noreturnFunctions.any (isCallToFun fn)
              if attrNoReturn || stdNoReturn then noflow else normal
          | _ => normal
      | .Sseq s1 s2 => seq (outcomesFuel fuel cfg s1) (outcomesFuel fuel cfg s2)
      | .Sif e s1 s2 => ifFlow cfg e (outcomesFuel fuel cfg s1)
          (outcomesFuel fuel cfg s2)
      | .Swhile e body =>
          catchBreak (loopFlow (ifFlow cfg e
            (catchContinue (outcomesFuel fuel cfg body)) breakFlow))
      | .Sdowhile body e =>
          catchBreak (loopFlow (seq (catchContinue (outcomesFuel fuel cfg body))
            (ifFlow cfg e normal breakFlow)))
      | .Sfor init e next body =>
          seq (outcomesFuel fuel cfg init)
            (catchBreak (loopFlow (ifFlow cfg e
              (seq (catchContinue (outcomesFuel fuel cfg body))
                (outcomesFuel fuel cfg next)) breakFlow)))
      | .Sbreak => breakFlow
      | .Scontinue => continueFlow
      | .Sswitch _ body =>
          let fl := catchBreak (switchFlow (outcomesFuel fuel cfg body))
          if containsDefault body then fl else either normal fl
      | .Slabeled (.Slabel label) body =>
          labelFlow label (outcomesFuel fuel cfg body)
      | .Slabeled (.Scase _ _) body | .Slabeled .Sdefault body =>
          caseFlow (outcomesFuel fuel cfg body)
      | .Sgoto label => gotoFlow label
      | .Sreturn _ => returnFlow
      | .Sblock sl => outcomesBlockFuel fuel cfg sl
      | .Sdecl _ | .Sasm .. => normal

private def outcomesBlockFuel : Nat → Config → List stmt → Flow
  | 0, _, _ => noflow
  | _ + 1, _, [] => normal
  | fuel + 1, cfg, s :: rest =>
      seq (outcomesFuel fuel cfg s) (outcomesBlockFuel fuel cfg rest)

end

private def outcomes (cfg : Config) (fuel : Nat) (s : stmt) : Flow :=
  outcomesFuel fuel cfg s

private def functionReturnsFuel (fuel : Nat) (cfg : Config) (body : stmt)
    (i : Inflow) : Outflow :=
  let o := outcomes cfg (statementFuel body + 1) body i
  if setSubset o.ogoto i.igoto then o
  else if fuel = 0 then o
  else functionReturnsFuel (fuel - 1) cfg body
    { i with igoto := setUnion i.igoto o.ogoto }

/-- Analyze a function body.  The first result says whether it can return at
    all; the second says whether it can fall through its closing brace. -/
def function_returns (cfg : Config) (body : stmt) : Bool × Bool :=
  let initial : Inflow :=
    { inormal := true, iswitch := false, igoto := setEmpty }
  let o := functionReturnsFuel (statementFuel body + 1) cfg body initial
  (o.onormal || o.oreturn, o.onormal)

/-- Default-hook convenience API matching the source module's common use. -/
def function_returns_default (body : stmt) : Bool × Bool :=
  function_returns defaultConfig body

end LCC.Cparser.Cflow
