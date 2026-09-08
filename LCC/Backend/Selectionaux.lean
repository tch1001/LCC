/-
  LCC — Lean C Compiler
  Port of `backend/Selectionaux.ml` — heuristics used by Cminor
  if-conversion.

  LCC targets x86-64, so the architecture-dependent `fast_cmove` decision
  is specialized to the existing `Archi.ptr64` definition.  OCaml's global
  command-line refs are represented by the explicit `Config` record.
-/
import LCC.Backend.Cminor
import LCC.Backend.CminorSel
import LCC.Backend.Selection
import LCC.X86.Archi

namespace LCC.Backend.Selectionaux

open LCC

/-! ## Cost model -/

def cost_unop : Cminor.UnaryOperation → Nat
  | .Ocast8unsigned | .Ocast8signed
  | .Ocast16unsigned | .Ocast16signed
  | .Onegint | .Onotint => 1
  | .Onegf | .Oabsf => 1
  | .Onegfs | .Oabsfs => 1
  | .Osingleoffloat | .Ofloatofsingle => 2
  | .Ointoffloat | .Ointuoffloat
  | .Ofloatofint | .Ofloatofintu
  | .Ointofsingle | .Ointuofsingle
  | .Osingleofint | .Osingleofintu => 0
  | .Onegl | .Onotl => if Archi.splitlong then 2 else 1
  | .Ointoflong | .Olongofint | .Olongofintu => 1
  | .Olongoffloat | .Olonguoffloat
  | .Ofloatoflong | .Ofloatoflongu
  | .Olongofsingle | .Olonguofsingle
  | .Osingleoflong | .Osingleoflongu => 0

def cost_binop : Cminor.BinaryOperation → Nat
  | .Oadd | .Osub => 1
  | .Omul => 2
  | .Odiv | .Odivu | .Omod | .Omodu => 0
  | .Oand | .Oor | .Oxor | .Oshl | .Oshr | .Oshru => 1
  | .Oaddf | .Osubf | .Omulf => 2
  | .Odivf => 10
  | .Oaddfs | .Osubfs | .Omulfs => 2
  | .Odivfs => 10
  | .Oaddl | .Osubl => if Archi.splitlong then 3 else 1
  | .Omull => if Archi.splitlong then 6 else 2
  | .Odivl | .Odivlu | .Omodl | .Omodlu => 0
  | .Oandl | .Oorl | .Oxorl => if Archi.splitlong then 2 else 1
  | .Oshll | .Oshrl | .Oshrlu => if Archi.splitlong then 4 else 1
  | .Ocmp _ | .Ocmpu _ => 2
  | .Ocmpf _ | .Ocmpfs _ => 2
  | .Ocmpl _ | .Ocmplu _ => 0

def cost_expr : Cminor.Expr → Nat
  | .Evar _ => 0
  | .Econst _ => 1
  | .Eunop op e => cost_unop op + cost_expr e
  | .Ebinop op e1 e2 => cost_binop op + cost_expr e1 + cost_expr e2
  | .Eload _ e => cost_expr e

/-! ## If-conversion predicates -/

def fast_cmove (ty : Typ) : Bool :=
  match ty with
  | .Tint => true
  | .Tlong => Archi.ptr64
  | _ => false

def cost_criterion (ifso ifnot : Cminor.Expr) : Bool :=
  let c1 := cost_expr ifso
  let c2 := cost_expr ifnot
  let delta := if c1 >= c2 then c1 - c2 else c2 - c1
  c1 + c2 ≤ 24 && delta ≤ 8

def is_const : Cminor.Expr → Bool
  | .Econst (.Ointconst _) => true
  | _ => false

def is_if : CminorSel.Stmt → Option Ident
  | .Sifthenelse
      (.CEcond (.Ccompuimm _ _)
        (.Econs (.Evar id) .Enil)) _ _ => some id
  | .Sseq .Sskip s2 => is_if s2
  | .Sseq (.Sbuiltin _ (.EF_debug _ _ _) _) s2 => is_if s2
  | .Sseq s1 s2 => is_if s1
  | _ => none

def optimization_criterion (id : Ident) (ifso ifnot : Cminor.Expr)
    (kont : CminorSel.Stmt) : Bool :=
  match is_if kont with
  | some id' => !(id' == id && (is_const ifso || is_const ifnot))
  | none => true

/-! ## Flag-dependent heuristic -/

structure Config : Type where
  /-- OCaml `Clflags.option_fifconversion`. -/
  option_fifconversion : Bool := true
  /-- OCaml `Clflags.option_Obranchless`. -/
  option_Obranchless : Bool := false
deriving Repr, DecidableEq, Inhabited

def defaultConfig : Config := {}

def if_conversion_heuristic (cfg : Config) (id : Ident) (_cond ifso ifnot : Cminor.Expr)
    (ty : Typ) (kont : CminorSel.Stmt) : Bool :=
  if !cfg.option_fifconversion then false
  else if cfg.option_Obranchless then true
  else
    fast_cmove ty && cost_criterion ifso ifnot &&
      optimization_criterion id ifso ifnot kont

/-! ## The `Selection` oracle

  `extraction/extraction.v`:

  ```
  Extract Constant Selection.if_conversion_heuristic =>
    "Selectionaux.if_conversion_heuristic".
  ```

  The OCaml function reads the mutable `Clflags` refs; here the two flags it
  needs are the explicit `Config` argument, so the oracle is built from one. -/

/-- CompCert's `Selectionaux.if_conversion_heuristic` as a
    `Selection.IfConversionHeuristic`, for the given flag settings. -/
@[reducible] def mkIfConversionHeuristic (cfg : Config) : LCC.Selection.IfConversionHeuristic where
  allow := if_conversion_heuristic cfg

/-- The heuristic with CompCert's initial flag values
    (`-fif-conversion` on, `-Obranchless` off). -/
instance instIfConversionHeuristic : LCC.Selection.IfConversionHeuristic :=
  mkIfConversionHeuristic defaultConfig

end LCC.Backend.Selectionaux
