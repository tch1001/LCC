/-
  Typed C units over all integer types, with side effects inside
  expressions, goto, and switch bodies of any shape. This is the second
  shared interface between elaboration, the C-to-C passes and C2C. The
  first one, CallSemantics, covers int alone.

  Operators, conversions and truth values are those of CompCert's Cop, at
  the converted type. A missing value stands for undefined behaviour, an
  unsupported form or an exhausted budget, and is never turned into a
  result. The budget bounds loop iterations, jumps and call depth. It is
  not spent on nesting, so equal programs agree at equal budgets.
-/
import LCC.Cparser.CallSemantics
import LCC.Cparser.Machine
import LCC.Cfrontend.Cop

namespace LCC.Cparser.CSemantics.Scalars
open Calls (Funs functions)

/-- The value of a local by stamp. Nothing is known about a variable that
    is uninitialized or whose lifetime has ended. -/
abbrev Store := Nat → Option Val

/-- The result of calling the function with a given stamp. -/
abbrev Oracle := Nat → List Val → Option Val

namespace Store

def empty : Store := fun _ => none

def set (ρ : Store) (i : Nat) (v : Val) : Store := fun j => if j = i then some v else ρ j

/-- The listed variables become indeterminate. -/
def clear (ρ : Store) (is : List Nat) : Store := fun j => if j ∈ is then none else ρ j

end Store

/-! ## Types and operators -/

/-- C2C's conversion of an integer kind. -/
def kindType (k : C.ikind) : Ctypes.type :=
  match k with
  | .IBool => .Tint .IBool .Unsigned Ctypes.noattr
  | .IChar =>
      .Tint .I8 (if Machine.config.char_signed then .Signed else .Unsigned) Ctypes.noattr
  | .ISChar => .Tint .I8 .Signed Ctypes.noattr
  | .IUChar => .Tint .I8 .Unsigned Ctypes.noattr
  | .IInt => .Tint .I32 .Signed Ctypes.noattr
  | .IUInt => .Tint .I32 .Unsigned Ctypes.noattr
  | .IShort => .Tint .I16 .Signed Ctypes.noattr
  | .IUShort => .Tint .I16 .Unsigned Ctypes.noattr
  | .ILong =>
      if Machine.config.sizeof_long == 8 then .Tlong .Signed Ctypes.noattr
      else .Tint .I32 .Signed Ctypes.noattr
  | .IULong =>
      if Machine.config.sizeof_long == 8 then .Tlong .Unsigned Ctypes.noattr
      else .Tint .I32 .Unsigned Ctypes.noattr
  | .ILongLong => .Tlong .Signed Ctypes.noattr
  | .IULongLong => .Tlong .Unsigned Ctypes.noattr

/-- The converted type of an object of the fragment. -/
def ctype : C.typ → Option Ctypes.type
  | .TInt k [] => some (kindType k)
  | _ => none

/-- An integer constant is stored at the width of its kind. -/
def literal (k : C.ikind) (n : Int) : Val :=
  match kindType k with
  | .Tlong _ _ => .Vlong (I64.repr n)
  | _ => .Vint (I32.repr n)

/- Integer operators consult neither memory nor composite definitions. -/

def convert (v : Val) (t u : C.typ) : Option Val := do
  Cop.sem_cast v (← ctype t) (← ctype u) Mem.empty

def truth (v : Val) (t : C.typ) : Option Bool := do
  Cop.bool_val v (← ctype t) Mem.empty

def unop (op : Cop.unary_operation) (v : Val) (t : C.typ) : Option Val := do
  Cop.sem_unary_operation op v (← ctype t) Mem.empty

def binop (op : Cop.binary_operation) (v : Val) (t : C.typ) (w : Val) (u : C.typ) :
    Option Val := do
  Cop.sem_binary_operation (PTree.empty _) op v (← ctype t) w (← ctype u) Mem.empty

/-- One more or one less, converted back to the type of the variable. -/
def stepped (d : Cop.incr_or_decr) (v : Val) (t : C.typ) : Option Val := do
  let u ← ctype t
  let w ← Cop.sem_incrdecr (PTree.empty _) d v u Mem.empty
  Cop.sem_cast w (Cop.incrdecr_type u) u Mem.empty

inductive Unary where
  | value (op : Cop.unary_operation)
  | same
  | step (d : Cop.incr_or_decr) (prefixed : Bool)
  | none

def unary : C.unary_operator → Unary
  | .Ominus => .value .Oneg
  | .Onot => .value .Onotint
  | .Olognot => .value .Onotbool
  | .Oplus => .same
  | .Opreincr => .step .Incr true
  | .Opredecr => .step .Decr true
  | .Opostincr => .step .Incr false
  | .Opostdecr => .step .Decr false
  | _ => .none

inductive Binary where
  | value (op : Cop.binary_operation)
  | comma
  | both
  | either
  | assign
  | update (op : Cop.binary_operation)
  | none

def binary : C.binary_operator → Binary
  | .Oadd => .value .Oadd | .Osub => .value .Osub | .Omul => .value .Omul
  | .Odiv => .value .Odiv | .Omod => .value .Omod | .Oand => .value .Oand
  | .Oor => .value .Oor | .Oxor => .value .Oxor
  | .Oshl => .value .Oshl | .Oshr => .value .Oshr
  | .Oeq => .value .Oeq | .One => .value .One | .Olt => .value .Olt
  | .Ogt => .value .Ogt | .Ole => .value .Ole | .Oge => .value .Oge
  | .Ocomma => .comma | .Ologand => .both | .Ologor => .either
  | .Oassign => .assign
  | .Oadd_assign => .update .Oadd | .Osub_assign => .update .Osub
  | .Omul_assign => .update .Omul | .Odiv_assign => .update .Odiv
  | .Omod_assign => .update .Omod | .Oand_assign => .update .Oand
  | .Oor_assign => .update .Oor | .Oxor_assign => .update .Oxor
  | .Oshl_assign => .update .Oshl | .Oshr_assign => .update .Oshr
  | .Oindex => .none

/-- The variable that an lvalue of the fragment names. -/
def place : C.exp → Option Nat
  | .mk (.EVar id) _ => some id.stamp
  | _ => none

/-! ## Unsequenced operands -/

mutual
/-- Every variable that occurs in an expression. -/
def vars : C.exp → List Nat
  | .mk (.EVar id) _ => [id.stamp]
  | .mk (.EUnop _ e) _ | .mk (.ECast _ e) _ => vars e
  | .mk (.EBinop _ a b _) _ => vars a ++ vars b
  | .mk (.EConditional c t f) _ => vars c ++ vars t ++ vars f
  | .mk (.ECall _ args) _ => varsList args
  | _ => []

def varsList : List C.exp → List Nat
  | [] => []
  | a :: as => vars a ++ varsList as
end

mutual
/-- The variables that some evaluation of an expression may modify. -/
def writes : C.exp → List Nat
  | .mk (.EUnop op e) _ =>
      match unary op with
      | .step _ _ => (place e).toList ++ writes e
      | _ => writes e
  | .mk (.ECast _ e) _ => writes e
  | .mk (.EBinop op a b _) _ =>
      match binary op with
      | .assign | .update _ => (place a).toList ++ writes a ++ writes b
      | _ => writes a ++ writes b
  | .mk (.EConditional c t f) _ => writes c ++ writes t ++ writes f
  | .mk (.ECall _ args) _ => writesList args
  | _ => []

def writesList : List C.exp → List Nat
  | [] => []
  | a :: as => writes a ++ writesList as
end

/-- Neither operand modifies a variable of the other one. C leaves the
    order of the two evaluations open and gives no meaning to a conflict.
    Without one, every order has the same result. -/
def apart (a b : C.exp) : Bool :=
  (writes a).all (fun i => !(vars b).contains i) && (writes b).all (fun i => !(vars a).contains i)

def apartAll : List C.exp → Bool
  | [] => true
  | a :: as => as.all (apart a) && apartAll as

/-! ## Expressions -/

mutual
/-- The value of an expression and the store after its side effects. The
    left operand goes first where C leaves the order open. An assignment
    has the converted value as its result. -/
def evalExp (φ : Oracle) (ρ : Store) : C.exp → Option (Val × Store)
  | .mk (.EConst (.CInt n k _)) _ => some (literal k n, ρ)
  | .mk (.EVar id) _ => do return (← ρ id.stamp, ρ)
  | .mk (.EUnop op e) _ =>
      match unary op with
      | .value u => do
          let (v, σ) ← evalExp φ ρ e
          return (← unop u v e.etyp, σ)
      | .same => evalExp φ ρ e
      | .step d first => do
          let i ← place e
          let old ← ρ i
          let new ← stepped d old e.etyp
          return (if first then new else old, ρ.set i new)
      | .none => none
  | .mk (.EBinop op a b tyop) _ =>
      match binary op with
      | .value o => do
          guard (apart a b)
          let (v, σ) ← evalExp φ ρ a
          let (w, τ) ← evalExp φ σ b
          return (← binop o v a.etyp w b.etyp, τ)
      | .comma => do
          let (_, σ) ← evalExp φ ρ a
          evalExp φ σ b
      | .both => do
          let (v, σ) ← evalExp φ ρ a
          if ← truth v a.etyp then
            let (w, τ) ← evalExp φ σ b
            return (Val.of_bool (← truth w b.etyp), τ)
          else return (Val.of_bool false, σ)
      | .either => do
          let (v, σ) ← evalExp φ ρ a
          if ← truth v a.etyp then return (Val.of_bool true, σ)
          else
            let (w, τ) ← evalExp φ σ b
            return (Val.of_bool (← truth w b.etyp), τ)
      | .assign => do
          let i ← place a
          guard (!(writes b).contains i)
          let (v, σ) ← evalExp φ ρ b
          let w ← convert v b.etyp a.etyp
          return (w, σ.set i w)
      | .update o => do
          let i ← place a
          guard (!(writes b).contains i)
          let (v, σ) ← evalExp φ ρ b
          let r ← binop o (← σ i) a.etyp v b.etyp
          let w ← convert r tyop a.etyp
          return (w, σ.set i w)
      | .none => none
  | .mk (.EConditional c t f) ty => do
      let (v, σ) ← evalExp φ ρ c
      if ← truth v c.etyp then
        let (w, τ) ← evalExp φ σ t
        return (← convert w t.etyp ty, τ)
      else
        let (w, τ) ← evalExp φ σ f
        return (← convert w f.etyp ty, τ)
  | .mk (.ECast ty e) _ => do
      let (v, σ) ← evalExp φ ρ e
      return (← convert v e.etyp ty, σ)
  | .mk (.ECall (.mk (.EVar id) (.TFun _ (some ps) false [])) args) _ => do
      guard (apartAll args)
      let (vs, σ) ← evalArgs φ ρ args (ps.map Prod.snd)
      return (← φ id.stamp vs, σ)
  | _ => none

/-- Arguments are converted to the types of the parameters. -/
def evalArgs (φ : Oracle) (ρ : Store) : List C.exp → List C.typ → Option (List Val × Store)
  | [], [] => some ([], ρ)
  | a :: as, t :: ts => do
      let (v, σ) ← evalExp φ ρ a
      let w ← convert v a.etyp t
      let (ws, τ) ← evalArgs φ σ as ts
      return (w :: ws, τ)
  | _, _ => none
end

def test (φ : Oracle) (a : C.exp) (ρ : Store) : Option (Bool × Store) := do
  let (v, σ) ← evalExp φ ρ a
  return (← truth v a.etyp, σ)

/-! ## Statements -/

/-- How a statement ends. A jump looks for its label further out. -/
inductive Flow where
  | normal (ρ : Store)
  | broken (ρ : Store)
  | continued (ρ : Store)
  | returned (v : Val)
  | jumped (l : String) (ρ : Store)

/-- Go on after a normal end. -/
def andThen (o : Flow) (k : Store → Option Flow) : Option Flow :=
  match o with
  | .normal ρ => k ρ
  | o => some o

/-- Go on after one execution of a loop body. -/
def again (o : Flow) (k : Store → Option Flow) : Option Flow :=
  match o with
  | .normal ρ | .continued ρ => k ρ
  | .broken ρ => some (.normal ρ)
  | o => some o

/-- A break in a switch body ends the switch. -/
def switched : Flow → Flow
  | .broken ρ => .normal ρ
  | o => o

/-- The loop `for (; head; next) body`. -/
def loop (head : Store → Option (Bool × Store)) (body : Store → Option Flow)
    (next : Store → Option Store) : Nat → Store → Option Flow
  | 0, _ => none
  | n+1, ρ => do
      let (b, σ) ← head ρ
      if b then again (← body σ) (fun τ => do loop head body next n (← next τ))
      else return .normal σ

/-- A place inside a statement where execution can start. -/
inductive Target where
  | label (l : String)
  | case (wide : Bool) (z : Int)
  | default

/-- The value of a case label at the type of the selector. -/
def caseValue (wide : Bool) (n : Int) : Int :=
  if wide then I64.unsigned (I64.repr n) else I32.unsigned (I32.repr n)

def Target.hits : Target → C.slabel → Bool
  | .label l, .Slabel l' => l == l'
  | .case w z, .Scase _ n => caseValue w n == z
  | .default, .Sdefault => true
  | _, _ => false

/-- A label is visible in the whole function. A case belongs to the
    nearest enclosing switch. -/
def Target.deep : Target → Bool
  | .label _ => true
  | _ => false

mutual
/-- The target lies in the statement. -/
def holds (t : Target) : C.stmt → Bool
  | .mk (.Slabeled l s) _ => t.hits l || holds t s
  | .mk (.Sseq a b) _ | .mk (.Sif _ a b) _ => holds t a || holds t b
  | .mk (.Swhile _ b) _ | .mk (.Sdowhile b _) _ | .mk (.Sfor _ _ _ b) _ => holds t b
  | .mk (.Sswitch _ b) _ => t.deep && holds t b
  | .mk (.Sblock ss) _ => holdsList t ss
  | _ => false

def holdsList (t : Target) : List C.stmt → Bool
  | [] => false
  | s :: ss => holds t s || holdsList t ss
end

/-- The variables declared directly in a block. -/
def locals : List C.stmt → List Nat
  | [] => []
  | .mk (.Sdecl d) _ :: ss => d.id.stamp :: locals ss
  | _ :: ss => locals ss

/-- The lifetimes of a block's variables end with its execution. A jump
    to a label in the same block does not leave it. -/
def leave (ss : List C.stmt) : Flow → Flow
  | .normal ρ => .normal (ρ.clear (locals ss))
  | .broken ρ => .broken (ρ.clear (locals ss))
  | .continued ρ => .continued (ρ.clear (locals ss))
  | .returned v => .returned v
  | .jumped l ρ => .jumped l (if holdsList (.label l) ss then ρ else ρ.clear (locals ss))

/-- An initializer is an assignment. Without one the variable becomes
    indeterminate each time the declaration is reached. -/
def declare (φ : Oracle) (ρ : Store) : C.decl → Option Store
  | .mk .Storage_auto id _ none => some (ρ.clear [id.stamp])
  | .mk .Storage_auto id ty (some (.Init_single e)) =>
      Prod.snd <$> evalExp φ ρ (.mk (.EBinop .Oassign (.mk (.EVar id) ty) e ty) ty)
  | _ => none

/-- The clauses of a for loop are skips or expression statements. Elab
    puts a declaration in a clause into an enclosing block. -/
def action (φ : Oracle) (ρ : Store) : C.stmt → Option Store
  | .mk .Sskip _ => some ρ
  | .mk (.Sdo e) _ => Prod.snd <$> evalExp φ ρ e
  | _ => none

/-- Where a switch body starts for a selector: at the matching case, else
    at the default label, else nowhere. -/
def select (wide : Bool) (z : Int) (b : C.stmt) : Option Target :=
  if holds (.case wide z) b then some (.case wide z)
  else if holds .default b then some .default else none

def selector (v : Val) (t : C.typ) : Option (Bool × Int) := do
  let u ← ctype t
  return (Cop.classify_switch u == .switch_case_l, ← Cop.sem_switch_arg v u)

mutual
/-- Statements of one activation, whose result is converted to `R`. The
    rules suit the tree before local hoisting as well as after it, where
    blocks no longer occur. -/
def run (φ : Oracle) (R : C.typ) (n : Nat) (ρ : Store) : C.stmt → Option Flow
  | .mk .Sskip _ => some (.normal ρ)
  | .mk (.Sdo e) _ => do
      let (_, σ) ← evalExp φ ρ e
      return .normal σ
  | .mk (.Sdecl d) _ => Flow.normal <$> declare φ ρ d
  | .mk (.Sreturn (some e)) _ => do
      let (v, _) ← evalExp φ ρ e
      return .returned (← convert v e.etyp R)
  | .mk .Sbreak _ => some (.broken ρ)
  | .mk .Scontinue _ => some (.continued ρ)
  | .mk (.Sgoto l) _ => some (.jumped l ρ)
  | .mk (.Slabeled _ s) _ => run φ R n ρ s
  | .mk (.Sseq s t) _ => do andThen (← run φ R n ρ s) (fun σ => run φ R n σ t)
  | .mk (.Sif a s t) _ => do
      let (b, σ) ← test φ a ρ
      if b then run φ R n σ s else run φ R n σ t
  | .mk (.Swhile a b) _ => loop (test φ a) (fun σ => run φ R n σ b) some n ρ
  | .mk (.Sdowhile b a) _ => do
      again (← run φ R n ρ b) (loop (test φ a) (fun σ => run φ R n σ b) some n)
  | .mk (.Sfor i a j b) _ => do
      loop (test φ a) (fun σ => run φ R n σ b) (fun σ => action φ σ j) n (← action φ ρ i)
  | .mk (.Sswitch e b) _ => do
      let (v, σ) ← evalExp φ ρ e
      let (wide, z) ← selector v e.etyp
      match select wide z b with
      | none => return .normal σ
      | some t => switched <$> resume φ R n t σ b
  | .mk (.Sblock ss) _ => leave ss <$> runList φ R n (ρ.clear (locals ss)) ss
  | _ => none

def runList (φ : Oracle) (R : C.typ) (n : Nat) (ρ : Store) : List C.stmt → Option Flow
  | [] => some (.normal ρ)
  | s :: ss => do andThen (← run φ R n ρ s) (fun σ => runList φ R n σ ss)

/-- Execution of a statement from a target inside it. -/
def resume (φ : Oracle) (R : C.typ) (n : Nat) (t : Target) (ρ : Store) :
    C.stmt → Option Flow
  | .mk (.Slabeled l s) _ => if t.hits l then run φ R n ρ s else resume φ R n t ρ s
  | .mk (.Sseq a b) _ =>
      if holds t a then do andThen (← resume φ R n t ρ a) (fun σ => run φ R n σ b)
      else resume φ R n t ρ b
  | .mk (.Sif _ a b) _ =>
      if holds t a then resume φ R n t ρ a else resume φ R n t ρ b
  | .mk (.Swhile a b) _ | .mk (.Sdowhile b a) _ => do
      again (← resume φ R n t ρ b) (loop (test φ a) (fun σ => run φ R n σ b) some n)
  | .mk (.Sfor _ a j b) _ => do
      again (← resume φ R n t ρ b) (fun σ => do
        loop (test φ a) (fun τ => run φ R n τ b) (fun τ => action φ τ j) n (← action φ σ j))
  | .mk (.Sswitch _ b) _ =>
      if t.deep then switched <$> resume φ R n t ρ b else none
  | .mk (.Sblock ss) _ => leave ss <$> resumeList φ R n t ρ ss
  | _ => none

def resumeList (φ : Oracle) (R : C.typ) (n : Nat) (t : Target) (ρ : Store) :
    List C.stmt → Option Flow
  | [] => none
  | s :: ss =>
      if holds t s then do andThen (← resume φ R n t ρ s) (fun σ => runList φ R n σ ss)
      else resumeList φ R n t ρ ss
end

/-! ## Functions -/

/-- An external, non-inline function without attributes or variable
    arguments whose result is an integer. -/
def header (f : C.fundef) : Bool :=
  f.fd_storage == .Storage_default && !f.fd_inline && f.fd_attrib.isEmpty &&
    !f.fd_vararg && (ctype f.fd_ret).isSome

/-- Parameters are initialized locals, and their number must match. -/
def bindParams : List (C.ident × C.typ) → List Val → Option Store
  | [], [] => some .empty
  | (id, _) :: ps, v :: vs => do return (← bindParams ps vs).set id.stamp v
  | _, _ => none

/-- Follow the jumps of an activation. Only a return statement gives a
    result. Falling off the end gives none, also in main, where Elab has
    already appended `return 0`. -/
def finish (enter : String → Store → Option Flow) : Nat → Flow → Option Val
  | _, .returned v => some v
  | n+1, .jumped l ρ => do finish enter n (← enter l ρ)
  | _, _ => none

def runFun (φ : Oracle) (n : Nat) (f : C.fundef) (vs : List Val) : Option Val := do
  guard (header f)
  let ρ ← bindParams f.fd_params vs
  finish (fun l σ => resume φ f.fd_ret n (.label l) σ f.fd_body) n
    (← run φ f.fd_ret n ρ f.fd_body)

/-- One unit of budget is spent on entering a function. The body and all
    calls it makes share the remaining budget. -/
def call (E : Funs) : Nat → Oracle
  | 0, _, _ => none
  | n+1, i, vs => do runFun (call E n) n (← E.lookup i) vs

/-- A unit may declare functions besides defining them. -/
def isFunction : C.typ → Bool
  | .TFun .. => true
  | _ => false

/-- The functions called main. Objects with static storage are not
    covered. An extern declaration on its own has no effect. -/
def mains : C.program → Option (List C.fundef)
  | [] => some []
  | ⟨.Gfundef f, _⟩ :: gs => do
      let fs ← mains gs
      return if f.fd_name.name == "main" then f :: fs else fs
  | ⟨.Gdecl (.mk sto _ ty none), _⟩ :: gs =>
      if sto == .Storage_extern || (sto == .Storage_default && isFunction ty) then mains gs
      else none
  | _ => none

theorem mains_of_findMain {p : C.program} {fs : List C.fundef} (h : findMain p = some fs) :
    mains p = some fs := by
  induction p generalizing fs with
  | nil => exact h
  | cons g gs ih =>
    rcases g with ⟨d, l⟩
    cases d with
    | Gfundef f =>
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      rw [mains, ih hr]
      exact h
    | Gdecl d =>
      rcases d with ⟨sto, id, ty, _ | e⟩
      · cases sto with
        | Storage_extern =>
          change (if id.name == "main" then none else findMain gs) = some fs at h
          split at h
          · contradiction
          · exact ih h
        | _ => contradiction
      · cases sto <;> contradiction
    | _ => contradiction

/-- The unique main is entered without arguments and returns an int. -/
def runProgram (n : Nat) (p : C.program) : Option Int32 := do
  let [f] ← mains p | none
  let .Vint v ← runFun (call (functions p) n) n f [] | none
  return v

/-- The program terminates with the given exit value. -/
def Returns (p : C.program) (r : Int32) : Prop := ∃ n, runProgram n p = some r

end LCC.Cparser.CSemantics.Scalars
