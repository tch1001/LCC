/-
  An executable big-step semantics for a fragment of the typed C tree
  between Elab and C2C. There are no calls, volatile accesses or escaping
  locals on a supported path. Arithmetic follows CompCert's 32-bit int
  operations. This is a partial observation, not a total C interpreter.
-/
import LCC.Cparser.C
import LCC.Lib.Integers

namespace LCC.Cparser.CSemantics

/-- Stamps, rather than names, bind elaborated variables. Declarations are
    retained after block exit because stamps in well-scoped typed C trees
    are globally fresh and no pointers are supported. -/
abbrev Store := List (Nat × Option Int32)

def read (ρ : Store) (i : Nat) : Option Int32 := (ρ.lookup i).join

/-- Assignment requires a declaration. Reading an uninitialized local fails. -/
def write (ρ : Store) (i : Nat) (v : Int32) : Option Store :=
  if (ρ.lookup i).isSome then some ((i, some v) :: ρ) else none

def boolInt (b : Bool) : Int32 := if b then I32.one else I32.zero

def unary (op : C.unary_operator) (x : Int32) : Option Int32 :=
  match op with
  | .Oplus => some x
  | .Ominus => some (I32.neg x)
  | .Onot => some (I32.not x)
  | .Olognot => some (I32.notbool x)
  | _ => none

/-- Pure operations only. Delay the second operand for short-circuiting. -/
def binary (op : C.binary_operator) (x : Int32) (rhs : Unit → Option Int32) :
    Option Int32 := do
  if op == .Ologand && x == I32.zero then return I32.zero
  if op == .Ologor && x != I32.zero then return I32.one
  let y ← rhs ()
  match op with
  | .Oadd => return I32.add x y
  | .Osub => return I32.sub x y
  | .Omul => return I32.mul x y
  | .Oand => return I32.and x y
  | .Oor => return I32.or x y
  | .Oxor => return I32.xor x y
  | .Oeq => return boolInt (I32.cmp .Ceq x y)
  | .One => return boolInt (I32.cmp .Cne x y)
  | .Olt => return boolInt (I32.cmp .Clt x y)
  | .Ogt => return boolInt (I32.cmp .Cgt x y)
  | .Ole => return boolInt (I32.cmp .Cle x y)
  | .Oge => return boolInt (I32.cmp .Cge x y)
  | .Odiv | .Omod =>
      if y == I32.zero || (x == I32.repr I32.min_signed && y == I32.mone) then none
      else return if op == .Odiv then I32.divs x y else I32.mods x y
  | .Oshl | .Oshr =>
      if I32.ltu y I32.iwordsize then
        return if op == .Oshl then I32.shl x y else I32.shr x y
      else none
  | .Ologand | .Ologor => return boolInt (y != I32.zero)
  | .Ocomma => return y
  | _ => none

/-- Pure expressions of signed int type. Check both operation and result
    annotations. The unchosen branch of a conditional need not have a value. -/
def evalExp (ρ : Nat → Option Int32) : C.exp → Option Int32
  | .mk (.EConst (.CInt n .IInt _)) (.TInt .IInt []) => some (I32.repr n)
  | .mk (.EVar id) (.TInt .IInt []) => ρ id.stamp
  | .mk (.EUnop op e) (.TInt .IInt []) => do unary op (← evalExp ρ e)
  | .mk (.EBinop op a b (.TInt .IInt [])) (.TInt .IInt []) => do
      binary op (← evalExp ρ a) (fun _ => evalExp ρ b)
  | .mk (.EConditional c t f) (.TInt .IInt []) => do
      if (← evalExp ρ c) == I32.zero then evalExp ρ f else evalExp ρ t
  | .mk (.ECast (.TInt .IInt []) e) (.TInt .IInt []) => evalExp ρ e
  | _ => none

def compound : C.binary_operator → Option C.binary_operator
  | .Oadd_assign => some .Oadd
  | .Osub_assign => some .Osub
  | .Omul_assign => some .Omul
  | .Odiv_assign => some .Odiv
  | .Omod_assign => some .Omod
  | .Oand_assign => some .Oand
  | .Oor_assign => some .Oor
  | .Oxor_assign => some .Oxor
  | .Oshl_assign => some .Oshl
  | .Oshr_assign => some .Oshr
  | _ => none

def stepOp : C.unary_operator → Option C.binary_operator
  | .Opreincr | .Opostincr => some .Oadd
  | .Opredecr | .Opostdecr => some .Osub
  | _ => none

private def updateExp (op : C.binary_operator) (lhs rhs : C.exp) : C.exp :=
  let ty := C.typ.TInt .IInt []
  .mk (.EBinop .Oassign lhs (.mk (.EBinop op lhs rhs ty) ty) ty) ty

/-- Only at an expression-statement boundary can the result of x++ be
    discarded. execCore permits only simple int-variable destinations,
    so duplicating the lvalue cannot duplicate any effects. -/
def lowerEffect (e : C.exp) : C.exp :=
  match e with
  | .mk (.EUnop op a) (.TInt .IInt []) =>
      match stepOp op with
      | some bin => updateExp bin a (.mk (.EConst (.CInt 1 .IInt "1")) (.TInt .IInt []))
      | none => e
  | .mk (.EBinop op a b (.TInt .IInt [])) (.TInt .IInt []) =>
      match compound op with
      | some bin => updateExp bin a b
      | none => e
  | _ => e

def execCore (ρ : Store) : C.exp → Option Store
  | .mk (.EBinop .Oassign (.mk (.EVar id) (.TInt .IInt [])) rhs (.TInt .IInt []))
      (.TInt .IInt []) => do write ρ id.stamp (← evalExp (read ρ) rhs)
  | e => do
      let _ ← evalExp (read ρ) e
      return ρ

def execExp (ρ : Store) (e : C.exp) : Option Store :=
  execCore ρ (lowerEffect e)

def declare (ρ : Store) : C.decl → Option Store
  | .mk .Storage_auto id (.TInt .IInt []) init => do
      guard (ρ.lookup id.stamp).isNone
      let v ← match init with
        | none => pure none
        | some (.Init_single e) => some <$> evalExp (read ρ) e
        | _ => none
      return (id.stamp, v) :: ρ
  | _ => none

inductive Outcome where
  | normal (ρ : Store)
  | returned (v : Int32)
  deriving Repr, DecidableEq

def seq (a : Option Outcome) (k : Store → Option Outcome) : Option Outcome :=
  match a with
  | none => none
  | some (.returned v) => some (.returned v)
  | some (.normal ρ) => k ρ

/-- The structured signed-int switch fragment, linearised in source order.
    Label values have already been converted to the switch type by Elab.
    Other control shapes are rejected even in an unselected arm, since they
    may hide additional case labels. -/
inductive SwitchOp where
  | caseOf (n : Int)
  | fallback
  | effect (e : C.exp)
  | ret (e : C.exp)
  | stop
  deriving Repr

abbrev SwitchCode := Option (List SwitchOp)

def appendSwitch (a b : SwitchCode) : SwitchCode := do return (← a) ++ (← b)

mutual
  def switchOps : C.stmt → SwitchCode
    | .mk .Sskip _ => some []
    | .mk .Sbreak _ => some [.stop]
    | .mk (.Sreturn (some e)) _ => some [.ret e]
    | .mk (.Sdo e) _ => some [.effect e]
    | .mk (.Sseq s t) _ => appendSwitch (switchOps s) (switchOps t)
    | .mk (.Sblock ss) _ => blockOps ss
    | .mk (.Slabeled (.Scase _ n) s) _ => appendSwitch (some [.caseOf n]) (switchOps s)
    | .mk (.Slabeled .Sdefault s) _ => appendSwitch (some [.fallback]) (switchOps s)
    | _ => none
  termination_by s => sizeOf s
  decreasing_by all_goals simp_wf; omega

  def blockOps : List C.stmt → SwitchCode
    | [] => some []
    | s :: ss => appendSwitch (switchOps s) (blockOps ss)
  termination_by ss => sizeOf ss
  decreasing_by all_goals simp_wf; omega
end

def defaultTarget : List SwitchOp → List SwitchOp
  | [] => []
  | .fallback :: rest => rest
  | _ :: rest => defaultTarget rest

/-- A matching case takes priority over default, including later cases. -/
def selectTarget (v : Int32) (otherwise : List SwitchOp) :
    List SwitchOp → List SwitchOp
  | [] => otherwise
  | .caseOf n :: rest => if v == I32.repr n then rest else selectTarget v otherwise rest
  | _ :: rest => selectTarget v otherwise rest

/-- Execution starts after the selected label, falls through later labels,
    and stops at break or return. No break escapes this switch. -/
def runArm (ρ : Store) : List SwitchOp → Option Outcome
  | [] | .stop :: _ => some (.normal ρ)
  | .caseOf _ :: rest | .fallback :: rest => runArm ρ rest
  | .ret e :: _ => .returned <$> evalExp (read ρ) e
  | .effect e :: rest => do runArm (← execExp ρ e) rest

def evalSwitch (ρ : Store) (e : C.exp) (body : C.stmt) : Option Outcome := do
  let v ← evalExp (read ρ) e
  let ops ← switchOps body
  runArm ρ (selectTarget v (defaultTarget ops) ops)

mutual
  def evalStmt (ρ : Store) : C.stmt → Option Outcome
    | .mk .Sskip _ => some (.normal ρ)
    | .mk (.Sdo e) _ => .normal <$> execExp ρ e
    | .mk (.Sdecl d) _ => .normal <$> declare ρ d
    | .mk (.Sreturn (some e)) _ => .returned <$> evalExp (read ρ) e
    | .mk (.Sseq a b) _ => seq (evalStmt ρ a) (fun σ => evalStmt σ b)
    | .mk (.Sif c t f) _ => do
        if (← evalExp (read ρ) c) == I32.zero then evalStmt ρ f else evalStmt ρ t
    | .mk (.Sblock ss) _ => evalBlock ρ ss
    | .mk (.Sswitch e body) _ => evalSwitch ρ e body
    | _ => none
  termination_by s => sizeOf s
  decreasing_by all_goals simp_wf; omega

  def evalBlock (ρ : Store) : List C.stmt → Option Outcome
    | [] => some (.normal ρ)
    | s :: ss => seq (evalStmt ρ s) (fun σ => evalBlock σ ss)
  termination_by ss => sizeOf ss
  decreasing_by all_goals simp_wf; omega
end

/-- Unblock hoists uninitialized locals. All initializers must appear in
    the statement stream where their evaluation is sequenced. -/
def enterLocal (ρ : Store) (d : C.decl) : Option Store :=
  if d.init.isNone then declare ρ d else none

def evalMain (f : C.fundef) : Option Int32 := do
  guard (f.fd_name.name == "main" && f.fd_storage == .Storage_default &&
    !f.fd_inline && f.fd_attrib.isEmpty && f.fd_params.isEmpty && !f.fd_vararg)
  let .TInt .IInt [] := f.fd_ret | none
  let ρ ← f.fd_locals.foldlM enterLocal []
  let .returned v ← evalStmt ρ f.fd_body | none
  return v

/-- Only the unique main can be entered. Other functions are unreachable
    (no call rule). Externs include Unblock's __builtin_debug prototype.
    No global objects are in the accessible store. -/
def findMain : C.program → Option (List C.fundef)
  | [] => some []
  | ⟨.Gfundef f, _⟩ :: gs => do
      let fs ← findMain gs
      return if f.fd_name.name == "main" then f :: fs else fs
  | ⟨.Gdecl (.mk .Storage_extern id _ none), _⟩ :: gs =>
      if id.name == "main" then none else findMain gs
  | _ => none

def evalProgram (p : C.program) : Option Int32 := do
  let [f] ← findMain p | none
  evalMain f

end LCC.Cparser.CSemantics
