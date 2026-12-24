/- Kinds of the values in registers of Linear functions.

   The physical convention keeps a floating argument or result only if it
   has the type that the signature gives. This check assigns to each
   register at each place in a function the kind of its value, or `lost` if
   the convention may have overwritten it. No instruction may read a lost
   register. The kinds at labels come from an untrusted analysis. -/
import Std.Data.HashMap
import LCC.ARM.Flat
import LCC.ARM.Lineartyping

namespace LCC.ARM

namespace Kind

/-- `lost` tells nothing about a value, `any` that it is still there. -/
def le : Kind → Kind → Bool
  | _, .lost => true
  | .lost, _ => false
  | _, .any => true
  | .single, .single => true
  | .double, .double => true
  | _, _ => false

def join : Kind → Kind → Kind
  | .lost, _ | _, .lost => .lost
  | .single, .single => .single
  | .double, .double => .double
  | _, _ => .any

def ofTyp : Typ → Kind
  | .Tsingle => .single
  | .Tfloat => .double
  | _ => .any

/-- What the signature tells about a register that the convention keeps. -/
def refine : Kind → Kind → Kind
  | .any, .single => .single
  | .any, .double => .double
  | k, _ => k

theorem refine_le (k k' : Kind) : (k.refine k').le k = true := by cases k <;> cases k' <;> rfl

theorem refine_lost {k k' : Kind} (h : k.refine k' ≠ .lost) : k ≠ .lost := by
  rintro rfl; exact h rfl

theorem filter_ofTyp {v : Val} {t : Typ} (h : v.has_type t) : (ofTyp t).filter v = v := by
  cases t <;> cases v <;> first | rfl | exact h.elim

theorem le_lost {k k' : Kind} (h : k.le k' = true) (n : k' ≠ .lost) : k ≠ .lost := by
  rintro rfl; cases k' <;> first | exact n rfl | contradiction

theorem le_filter {k k' : Kind} (h : k.le k' = true) (n : k' ≠ .lost) {v : Val}
    (e : k.filter v = v) : k'.filter v = v := by
  cases k <;> cases k' <;> first | contradiction | exact e | rfl

end Kind

namespace Flat
open Asmexpand

theorem border_saved (xs : List Copy) {r : Mreg} (h : is_callee_save r = true) : border xs r = .any := by
  have nf : ∀ n : Int, (r == freg_param n) = false := by
    intro n; rw [beq_eq_false_iff_ne]; rintro rfl; simp at h
  have ni : ∀ n : Int, (r == ireg_param n) = false := by
    intro n; rw [beq_eq_false_iff_ne]; rintro rfl; simp at h
  unfold border
  rw [if_neg]
  simp only [List.any_eq_true, not_exists, not_and]
  intro a _ e
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at e
  rcases e.2 with e|e
  · cases a <;> simp [Copy.touches, nf, ni] at e
  · subst e; cases a <;> simp [Copy.mreg] at h

end Flat

/-- What the calling convention of the assembly output does to registers. -/
def physical (cfg : Config) : Passage where
  args sg := Flat.border (Asmexpand.argumentCopies cfg sg)
  results sg := Flat.border (Asmexpand.resultCopies cfg sg)
  args_saved _ _ h := Flat.border_saved _ h
  results_saved _ _ h := Flat.border_saved _ h

namespace Kinds
open Linear

/-! ## Tables of kinds -/

structure Abs where
  vals : Array Kind
  deriving DecidableEq, Inhabited

namespace Abs

def get (a : Abs) (r : Mreg) : Kind := a.vals.getD r.ctorIdx .lost
def of (f : Mreg → Kind) : Abs := ⟨(all_mregs.map f).toArray⟩

@[simp] theorem get_of (f : Mreg → Kind) (r : Mreg) : (of f).get r = f r := by cases r <;> rfl

def le (a b : Abs) : Bool := all_mregs.all fun r => (a.get r).le (b.get r)

theorem le_get {a b : Abs} (h : a.le b = true) (r : Mreg) : (a.get r).le (b.get r) = true :=
  List.all_eq_true.mp h r (all_mregs_complete r)

def join (a b : Abs) : Abs := of fun r => (a.get r).join (b.get r)

end Abs

/-! ## Kinds at calls -/

/-- The kind of the argument that the signature puts into a register. -/
def argKind (cfg : Config) (sg : Signature) (r : Mreg) : Kind :=
  match ((loc_arguments cfg sg).zip (proj_sig_args sg)).find? fun x => x.1 = .One (.R r) with
  | some x => .ofTyp x.2
  | none => .any

/-- The kind of a result in one register. -/
def resKind (cfg : Config) (sg : Signature) : Kind :=
  match loc_result cfg sg with
  | .One _ => .ofTyp (proj_sig_res sg)
  | .Twolong .. => .any

/-- What a function finds in registers when it starts. -/
def expect (cfg : Config) (sg : Signature) (r : Mreg) : Kind :=
  if is_callee_save r then .any
  else if .R r ∈ regs_of_rpairs (loc_arguments cfg sg) then
    ((physical cfg).args sg r).refine (argKind cfg sg r)
  else .lost

/-- What a function leaves in the registers that it need not save. Without
    a result it leaves nothing. -/
def given (cfg : Config) (sg : Signature) (r : Mreg) : Kind :=
  if is_callee_save r || sg.sig_res = .Xvoid then .lost
  else if r ∈ regs_of_rpair (loc_result cfg sg) then
    ((physical cfg).results sg r).refine (resKind cfg sg)
  else .lost

/-- After a call the saved registers hold what they held before. -/
def after (cfg : Config) (sg : Signature) (a : Mreg → Kind) (r : Mreg) : Kind :=
  if is_callee_save r then a r else given cfg sg r

/-- Results are passed in the same way. -/
def sameResults (cfg : Config) (sg sg' : Signature) : Bool :=
  loc_result cfg sg = loc_result cfg sg' ∧ resKind cfg sg = resKind cfg sg' ∧
    (sg.sig_res = .Xvoid ↔ sg'.sig_res = .Xvoid) ∧ Asmexpand.resultCopies cfg sg = Asmexpand.resultCopies cfg sg'

/-! ## Instructions -/

def destroy (l : List Mreg) (a : Mreg → Kind) (r : Mreg) : Kind := if r ∈ l then .any else a r
def put (r : Mreg) (k : Kind) (a : Mreg → Kind) (r' : Mreg) : Kind := if r' = r then k else a r'

def setres : BuiltinRes Mreg → Kind → (Mreg → Kind) → Mreg → Kind
  | .BR r, k, a => put r k a
  | .BR_none, _, a => a
  | .BR_splitlong hi lo, _, a => setres lo .any (setres hi .any a)

def reads (a : Mreg → Kind) (l : List Mreg) : Bool := l.all fun r => a r != .lost

def readsLoc (a : Mreg → Kind) : Loc → Bool
  | .R r => a r != .lost
  | .S .. => true

def readsFn (a : Mreg → Kind) : Sum Mreg Ident → Bool
  | .inl r => a r != .lost
  | .inr _ => true

/-- The address of a tail-called function is not in a restored register. -/
def callerFn : Sum Mreg Ident → Bool
  | .inl r => !is_callee_save r
  | .inr _ => true

/-- The kind of the result of an operation. -/
def opKind (a : Mreg → Kind) (op : Operation) (args : List Mreg) : Kind :=
  match is_move_operation op args with
  | some r => a r
  | none => .ofTyp (type_of_operation op).2

def within (a b : Mreg → Kind) : Bool := all_mregs.all fun r => (a r).le (b r)

/-- Kinds after an instruction. `none`: the instruction is not accepted. -/
def post (cfg : Config) (f : Function) (i : Instruction) (a : Mreg → Kind) : Option (Mreg → Kind) :=
  match i with
  | .Lgetstack sl _ ty dst => some (put dst (.ofTyp ty) (destroy (LTL.destroyed_by_getstack sl) a))
  | .Lsetstack src _ _ ty => if a src != .lost then some (destroy (destroyed_by_setstack ty) a) else none
  | .Lop op args res =>
      if reads a args then some (put res (opKind a op args) (destroy (destroyed_by_op cfg op) a)) else none
  | .Lload chunk addr args dst =>
      if reads a args then
        some (put dst (.ofTyp (type_of_chunk chunk)) (destroy (destroyed_by_load chunk addr) a))
      else none
  | .Lstore chunk addr args src =>
      if reads a (src :: args) then some (destroy (destroyed_by_store chunk addr) a) else none
  | .Lcall sg ros =>
      if readsFn a ros && within a (expect cfg sg) then some (after cfg sg a) else none
  | .Ltailcall sg ros =>
      if readsFn a ros && callerFn ros &&
          (all_mregs.all fun r => is_callee_save r || (a r).le (expect cfg sg r)) &&
          sameResults cfg sg f.fn_sig then some a else none
  | .Lbuiltin ef args res =>
      if (params_of_builtin_args args).all (readsLoc a) then
        some (setres res (.ofTyp (proj_sig_res (ef_sig ef))) (destroy (destroyed_by_builtin ef) a))
      else none
  | .Llabel _ | .Lgoto _ => some a
  | .Lcond cond args _ => if reads a args then some (destroy (destroyed_by_cond cond) a) else none
  | .Ljumptable arg _ => if a arg != .lost then some (destroy destroyed_by_jumptable a) else none
  | .Lreturn =>
      if all_mregs.all fun r => is_callee_save r || (a r).le (given cfg f.fn_sig r) then some a else none

def targets : Instruction → List Label
  | .Lgoto l | .Lcond _ _ l => [l]
  | .Ljumptable _ t => t
  | _ => []

def falls : Instruction → Bool
  | .Lgoto _ | .Ljumptable .. | .Ltailcall .. | .Lreturn => false
  | _ => true

abbrev Table := Label → Option Abs

/-- `none` stands for a place that is not reached from above. -/
def walk (cfg : Config) (f : Function) (table : Table) : Code → Option Abs → Bool
  | [], _ => true
  | .Llabel l :: c, st =>
      match table l with
      | some b => (match st with | none => true | some a => a.le b) && walk cfg f table c (some b)
      | none => st.isNone && walk cfg f table c none
  | _ :: c, none => walk cfg f table c none
  | i :: c, some a =>
      match (post cfg f i a.get).map Abs.of with
      | none => false
      | some b =>
          (targets i).all (fun l => match table l with | some b' => b.le b' | none => false) &&
            walk cfg f table c (if falls i then some b else none)

/-! ## Analysis -/

/-- One pass over the code. Labels only move up. -/
def scan (cfg : Config) (f : Function) :
    Code → Option Abs → Std.HashMap Nat Abs × Bool → Std.HashMap Nat Abs × Bool
  | [], _, t => t
  | .Llabel l :: c, st, t =>
      let t := match st with | none => t | some a => raise l a t
      scan cfg f c t.1[l.toNat]? t
  | _ :: c, none, t => scan cfg f c none t
  | i :: c, some a, t =>
      let b := Abs.of ((post cfg f i a.get).getD fun _ => .lost)
      scan cfg f c (if falls i then some b else none) ((targets i).foldl (fun t l => raise l b t) t)
where
  raise (l : Label) (a : Abs) (t : Std.HashMap Nat Abs × Bool) : Std.HashMap Nat Abs × Bool :=
    match t.1[l.toNat]? with
    | none => (t.1.insert l.toNat a, true)
    | some b => if a.le b then t else (t.1.insert l.toNat (a.join b), true)

def fixpoint (cfg : Config) (f : Function) (start : Abs) :
    Nat → Std.HashMap Nat Abs → Std.HashMap Nat Abs
  | 0, t => t
  | n+1, t =>
      match scan cfg f f.fn_code (some start) (t,false) with
      | (t',true) => fixpoint cfg f start n t'
      | (t',false) => t'

def start (cfg : Config) (f : Function) : Abs :=
  .of (destroy destroyed_at_function_entry (expect cfg f.fn_sig))

def analyse (cfg : Config) (f : Function) : Table :=
  let t := fixpoint cfg f (start cfg f) (f.fn_code.length+1) {}
  fun l => t[l.toNat]?

/-! ## Check -/

def checkFunction (cfg : Config) (f : Function) : Bool :=
  walk cfg f (analyse cfg f) f.fn_code (some (start cfg f))

/-- An external function finds its arguments and its result is kept. -/
def checkExternal (cfg : Config) (sg : Signature) : Bool :=
  ((regs_of_rpairs (loc_arguments cfg sg)).all fun l =>
    match l with
    | .R r => expect cfg sg r != .lost
    | .S .. => true) &&
  match loc_result cfg sg with
  | .One r => (Kind.ofTyp (proj_sig_res sg)).le (given cfg sg r)
  | .Twolong a b => Kind.any.le (given cfg sg a) && Kind.any.le (given cfg sg b)

def checkFundef (cfg : Config) : Linear.Fundef → Bool
  | .Internal f => checkFunction cfg f
  | .External ef => checkExternal cfg (ef_sig ef)

def checkProgram (cfg : Config) (p : Linear.Program) : Bool :=
  p.prog_defs.all fun d => match d.2 with | .Gfun fd => checkFundef cfg fd | .Gvar _ => true

end Kinds
end LCC.ARM
