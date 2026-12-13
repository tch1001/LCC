/-
  Executable target-parametric Cminor expression evaluation. The shared
  syntax contains 64-bit offset fields. A narrower target accepts only a
  lossless encoding of its actual pointer offset.
-/
import LCC.Target.Float
import LCC.Target.Operators
import LCC.Backend.Cminor

namespace LCC.Target.Cminor

open LCC.Cminor
variable {t : Target}

def offset? (t : Target) (off : LCC.Ptrofs) : Option t.Ptrofs :=
  let d := off.setWidth t.pointerBits
  if d.setWidth 64 = off then some d else none

theorem offset_exact (t : Target) (d : t.Ptrofs) : offset? t (d.setWidth 64) = some d := by
  have h : t.pointerBits ≤ 64 := by rcases t.pointerBits_range with h | h <;> omega
  simp only [offset?, BitVec.setWidth_setWidth_of_le d h, BitVec.setWidth_eq, ↓reduceIte]

theorem offset_sound {off : LCC.Ptrofs} {d : t.Ptrofs} (h : offset? t off = some d) :
    d.setWidth 64 = off := by
  simp only [offset?] at h
  split at h <;> first | contradiction | cases h; assumption

def eval_constant (symbols : Ident → Option Block) (sp : Value t) :
    Constant → Option (Value t)
  | .Ointconst n => some (.int n)
  | .Olongconst n => some (.long n)
  | .Ofloatconst f => some (.float f)
  | .Osingleconst f => some (.single f)
  | .Oaddrsymbol id off => do
      let d ← offset? t off
      return match symbols id with
        | some b => .ptr b d
        | none => .undef
  | .Oaddrstack off => do
      let d ← offset? t off
      return sp.offset_ptr d

/-- The explicit shared cases use the actual target-independent evaluator.
    No wildcard routes unhandled operations through the deployed target. -/
def eval_unop (op : UnaryOperation) (x : Value t) : Option (Value t) :=
  match op with
  | .Osingleoffloat => some (match x with | .float f => .single (t.to_single f) | _ => .undef)
  | .Ofloatofsingle => some (match x with | .single f => .float (t.of_single f) | _ => .undef)
  | .Ocast8unsigned | .Ocast8signed | .Ocast16unsigned | .Ocast16signed
  | .Onegint | .Onotint | .Onegf | .Oabsf | .Onegfs | .Oabsfs
  | .Ointoffloat | .Ointuoffloat | .Ofloatofint | .Ofloatofintu
  | .Ointofsingle | .Ointuofsingle | .Osingleofint | .Osingleofintu
  | .Onegl | .Onotl | .Ointoflong | .Olongofint | .Olongofintu
  | .Olongoffloat | .Olonguoffloat | .Ofloatoflong | .Ofloatoflongu
  | .Olongofsingle | .Olonguofsingle | .Osingleoflong | .Osingleoflongu =>
      (LCC.Cminor.eval_unop op x.toVal).map (Value.ofVal t)

private def floats (op : Float → Float → Float) (x y : Value t) : Value t :=
  match x, y with
  | .float f, .float g => .float (op f g)
  | _, _ => .undef

private def singles (op : Float32' → Float32' → Float32') (x y : Value t) : Value t :=
  match x, y with
  | .single f, .single g => .single (op f g)
  | _, _ => .undef

def eval_binop (op : BinaryOperation) (x y : Value t) (m : Memory t) : Option (Value t) :=
  match op with
  | .Oadd => some (x.add y)
  | .Osub => some (x.sub y)
  | .Oaddl => some (x.addl y)
  | .Osubl => some (x.subl y)
  | .Ocmpu c => some (Value.ofVal t (Val.of_optbool (x.cmpu_bool (Mem.valid_pointer m.raw) c y)))
  | .Ocmplu c => ((x.cmplu_bool (Mem.valid_pointer m.raw) c y).map Val.of_bool).map (Value.ofVal t)
  | .Oaddf => some (floats (fp64.add t) x y)
  | .Osubf => some (floats (fp64.sub t) x y)
  | .Omulf => some (floats (fp64.mul t) x y)
  | .Odivf => some (floats (fp64.div t) x y)
  | .Oaddfs => some (singles (fp32.add t) x y)
  | .Osubfs => some (singles (fp32.sub t) x y)
  | .Omulfs => some (singles (fp32.mul t) x y)
  | .Odivfs => some (singles (fp32.div t) x y)
  | .Omul | .Odiv | .Odivu | .Omod | .Omodu | .Oand | .Oor | .Oxor | .Oshl | .Oshr | .Oshru
  | .Omull | .Odivl | .Odivlu | .Omodl | .Omodlu | .Oandl | .Oorl | .Oxorl
  | .Oshll | .Oshrl | .Oshrlu | .Ocmp _ | .Ocmpf _ | .Ocmpfs _ | .Ocmpl _ =>
      (LCC.Cminor.eval_binop op x.toVal y.toVal m.raw).map (Value.ofVal t)

/-- Symbols are supplied separately from the fixed Genv, so a caller
    need not construct a program with x86-64 initializers. -/
def eval (symbols : Ident → Option Block) (sp : Value t) (vars : Ident → Option (Value t))
    (m : Memory t) : Expr → Option (Value t)
  | .Evar id => vars id
  | .Econst c => eval_constant symbols sp c
  | .Eunop op x => do eval_unop op (← eval symbols sp vars m x)
  | .Ebinop op x y => do
      let a ← eval symbols sp vars m x
      let b ← eval symbols sp vars m y
      eval_binop op a b m
  | .Eload c a => do m.loadv c (← eval symbols sp vars m a)

private theorem mapped (v : Option Val) :
    (v.map (Value.ofVal built)).map Value.toVal = v := by
  cases v <;> simp [Value.toVal_ofVal_built]

theorem constant_built (ge : genv) (sp : Value built) (c : Constant) :
    (eval_constant (Genv.find_symbol ge) sp c).map Value.toVal =
      LCC.Cminor.eval_constant ge sp.toVal c := by
  have ho (d : LCC.Ptrofs) : offset? built d = some d := by
    simp [offset?, built, pointerBits, ptr64]
    rfl
  cases c with
  | Oaddrsymbol id d =>
    cases he : Genv.find_symbol ge id <;>
      simp [eval_constant, ho, he, LCC.Cminor.eval_constant, Genv.symbol_address] <;> rfl
  | Oaddrstack d =>
    simp [eval_constant, ho, LCC.Cminor.eval_constant]
    exact congrArg some (Value.offset_built sp d)
  | _ => rfl

theorem unop_built (op : UnaryOperation) (x : Value built) :
    (eval_unop op x).map Value.toVal = LCC.Cminor.eval_unop op x.toVal := by
  cases op <;> first | exact mapped _ | cases x <;> rfl

theorem binop_built (op : BinaryOperation) (x y : Value built) (m : Memory built) :
    (eval_binop op x y m).map Value.toVal = LCC.Cminor.eval_binop op x.toVal y.toVal m.raw := by
  cases op with
  | Oadd => exact congrArg some (Value.add_built x y)
  | Osub => exact congrArg some (Value.sub_built x y)
  | Oaddl => exact congrArg some (Value.addl_built x y)
  | Osubl => exact congrArg some (Value.subl_built x y)
  | Ocmpu c =>
    simp [eval_binop, Value.cmpu_built, Value.toVal_ofVal_built, LCC.Cminor.eval_binop, Val.cmpu]
  | Ocmplu c =>
    simp only [eval_binop, Value.cmplu_built, mapped]
    rfl
  | Oaddf | Osubf | Omulf | Odivf | Oaddfs | Osubfs | Omulfs | Odivfs =>
    cases x <;> cases y <;> rfl
  | _ => simp only [eval_binop, mapped]

private theorem bind_map (arg : Option (Value built))
    (f : Value built → Option (Value built)) (g : Val → Option Val)
    (h : ∀ a, (f a).map Value.toVal = g a.toVal) :
    (arg.bind f).map Value.toVal = (arg.map Value.toVal).bind g := by
  cases arg with
  | none => rfl
  | some a => exact h a

/-- Run the selected evaluator at the built target in an actual Cminor
    environment, without an assumed evaluation derivation. -/
def run (ge : genv) (sp : Val) (e : env) (m : Mem) (x : Expr) : Option Val :=
  (eval (Genv.find_symbol ge) (Value.ofVal built sp)
    (fun i => (PTree.get i e).map (Value.ofVal built)) ⟨m⟩ x).map Value.toVal

/-- Complete correspondence with the relational evaluator at the deployed
    target. Applies to all expressions, including stuck evaluations. -/
theorem run_iff (ge : genv) (sp : Val) (e : env) (m : Mem) (x : Expr) (v : Val) :
    run ge sp e m x = some v ↔ EvalExpr ge sp e m x v := by
  induction x generalizing v with
  | Evar i =>
    simp only [run, eval, mapped]
    constructor
    · exact EvalExpr.eval_Evar
    · intro h; cases h; assumption
  | Econst c =>
    simp only [run, eval, constant_built, Value.toVal_ofVal_built]
    constructor
    · exact EvalExpr.eval_Econst
    · intro h; cases h; assumption
  | Eunop op x ih =>
    have step : run ge sp e m (.Eunop op x) =
        (run ge sp e m x).bind (LCC.Cminor.eval_unop op) := by
      unfold run
      rw [eval]
      apply bind_map
      exact unop_built op
    rw [step, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨a, ha, hv⟩
      exact .eval_Eunop ((ih a).mp ha) hv
    · intro h
      cases h with
      | eval_Eunop ha hv => exact ⟨_, (ih _).mpr ha, hv⟩
  | Ebinop op x y ix iy =>
    have step : run ge sp e m (.Ebinop op x y) =
        (run ge sp e m x).bind fun a => (run ge sp e m y).bind fun b =>
          LCC.Cminor.eval_binop op a b m := by
      unfold run
      rw [eval]
      apply bind_map
      intro a
      apply bind_map
      intro b
      exact binop_built op a b ⟨m⟩
    rw [step, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨b, hb, hv⟩ := Option.bind_eq_some_iff.mp h
      exact .eval_Ebinop ((ix a).mp ha) ((iy b).mp hb) hv
    · intro h
      cases h with
      | eval_Ebinop ha hb hv =>
        exact ⟨_, (ix _).mpr ha, Option.bind_eq_some_iff.mpr ⟨_, (iy _).mpr hb, hv⟩⟩
  | Eload c x ih =>
    have step : run ge sp e m (.Eload c x) =
        (run ge sp e m x).bind (Mem.loadv c m) := by
      unfold run
      rw [eval]
      apply bind_map
      exact Memory.loadv_built ⟨m⟩ c
    rw [step, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨a, ha, hv⟩
      exact .eval_Eload ((ih a).mp ha) hv
    · intro h
      cases h with
      | eval_Eload ha hv => exact ⟨_, (ih _).mpr ha, hv⟩

theorem stuck_iff (ge : genv) (sp : Val) (e : env) (m : Mem) (x : Expr) :
    run ge sp e m x = none ↔ ¬ ∃ v, EvalExpr ge sp e m x v := by
  simp only [← run_iff]
  cases run ge sp e m x <;> simp

end LCC.Target.Cminor
