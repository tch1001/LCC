/-
  Integer expression elaboration. A declarative relation between the
  parser and frontend trees, a validator producing evidence, and an
  observation theorem quantified over compatible name/stamp environments.
-/
import LCC.Cparser.Cabs
import LCC.Cparser.CSemantics

namespace LCC.Cparser.ElabProof

abbrev intTy := C.typ.TInt .IInt []
abbrev Scope := List C.ident

def resolve (Γ : Scope) (x : String) : Option C.ident :=
  Γ.find? (fun i => i.name == x)

/-- Re-read the source spelling independently of Elab's suffix, overflow
    and type-selection code. Only unsuffixed signed int is supported. -/
def digit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

def digits (base : Nat) (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs => do
      let d ← digit c
      guard (d < base)
      digits base (acc * base + d) cs

def literal (s : String) : Option Int := do
  let (base, cs) := match s.toList with
    | '0' :: 'x' :: rest | '0' :: 'X' :: rest => (16, rest)
    | '0' :: rest => (8, '0' :: rest)
    | rest => (10, rest)
  guard (!cs.isEmpty)
  let n ← digits base 0 cs
  guard (n < 2^31)
  return Int.ofNat n

def unaryOp : unary_operator → Option C.unary_operator
  | .MINUS => some .Ominus
  | .PLUS => some .Oplus
  | .NOT => some .Olognot
  | .BNOT => some .Onot
  | _ => none

def binaryOp : binary_operator → Option C.binary_operator
  | .ADD => some .Oadd
  | .SUB => some .Osub
  | .MUL => some .Omul
  | .DIV => some .Odiv
  | .MOD => some .Omod
  | .BAND => some .Oand
  | .BOR => some .Oor
  | .XOR => some .Oxor
  | .SHL => some .Oshl
  | .SHR => some .Oshr
  | .EQ => some .Oeq
  | .NE => some .One
  | .LT => some .Olt
  | .GT => some .Ogt
  | .LE => some .Ole
  | .GE => some .Oge
  | .AND => some .Ologand
  | .OR => some .Ologor
  | .COMMA => some .Ocomma
  | _ => none

/-- The common judgement is always signed, unqualified int. Both the
    annotation on a binary operation and its result must be int. -/
inductive IntExpr (Γ : Scope) : expression → C.exp → Prop where
  | const {s n} : literal s = some n →
      IntExpr Γ (.CONSTANT (.CONST_INT s)) (.mk (.EConst (.CInt n .IInt s)) intTy)
  | var {x id} : resolve Γ x = some id →
      IntExpr Γ (.VARIABLE x) (.mk (.EVar id) intTy)
  | unary {op op' a a'} : unaryOp op = some op' → IntExpr Γ a a' →
      IntExpr Γ (.UNARY op a) (.mk (.EUnop op' a') intTy)
  | binary {op op' a b a' b'} : binaryOp op = some op' →
      IntExpr Γ a a' → IntExpr Γ b b' →
      IntExpr Γ (.BINARY op a b) (.mk (.EBinop op' a' b' intTy) intTy)
  | cond {c a b c' a' b'} : IntExpr Γ c c' → IntExpr Γ a a' → IntExpr Γ b b' →
      IntExpr Γ (.QUESTION c a b) (.mk (.EConditional c' a' b') intTy)
  | cast {a a'} : IntExpr Γ a a' →
      IntExpr Γ (.CAST ([.SpecType .Tint], .JUSTBASE) (.SINGLE_INIT a))
        (.mk (.ECast intTy a') intTy)

theorem IntExpr.type {Γ s t} (h : IntExpr Γ s t) : t.etyp = intTy := by
  cases h <;> rfl

/-- Successful checks contain proofs, erased when compiling the validator. -/
structure Certificate (P : Prop) : Type where
  down : P

abbrev Checked (P : Prop) := Option (Certificate P)

def verify {P : Prop} [Decidable P] : Checked P :=
  if h : P then some ⟨h⟩ else none

def checkExpr (Γ : Scope) (s : expression) (t : C.exp) : Checked (IntExpr Γ s t) :=
  match s, t with
  | .CONSTANT (.CONST_INT str), .mk (.EConst (.CInt n .IInt txt)) (.TInt .IInt []) =>
      if h : str = txt then
        verify (P := literal str = some n) >>= fun hl =>
        some ⟨h ▸ IntExpr.const hl.down⟩
      else none
  | .VARIABLE x, .mk (.EVar id) (.TInt .IInt []) =>
      verify (P := resolve Γ x = some id) >>= fun h =>
      some ⟨.var h.down⟩
  | .UNARY op a, .mk (.EUnop op' a') (.TInt .IInt []) =>
      verify (P := unaryOp op = some op') >>= fun h =>
      checkExpr Γ a a' >>= fun ha =>
      some ⟨.unary h.down ha.down⟩
  | .BINARY op a b, .mk (.EBinop op' a' b' (.TInt .IInt [])) (.TInt .IInt []) =>
      verify (P := binaryOp op = some op') >>= fun h =>
      checkExpr Γ a a' >>= fun ha =>
      checkExpr Γ b b' >>= fun hb =>
      some ⟨.binary h.down ha.down hb.down⟩
  | .QUESTION c a b, .mk (.EConditional c' a' b') (.TInt .IInt []) =>
      checkExpr Γ c c' >>= fun hc =>
      checkExpr Γ a a' >>= fun ha =>
      checkExpr Γ b b' >>= fun hb =>
      some ⟨.cond hc.down ha.down hb.down⟩
  | .CAST ([.SpecType .Tint], .JUSTBASE) (.SINGLE_INIT a),
      .mk (.ECast (.TInt .IInt []) a') (.TInt .IInt []) =>
      checkExpr Γ a a' >>= fun ha =>
      some ⟨.cast ha.down⟩
  | _, _ => none

theorem checked_sound {P : Prop} {c : Checked P} (ok : c.isSome = true) : P := by
  cases c with
  | none => contradiction
  | some h => exact h.down

theorem checkExpr_sound {Γ s t} (ok : (checkExpr Γ s t).isSome = true) : IntExpr Γ s t :=
  checked_sound ok

theorem checkExpr_complete {Γ s t} (h : IntExpr Γ s t) :
    checkExpr Γ s t = some ⟨h⟩ := by
  induction h <;> simp_all [checkExpr, verify]

theorem literal_range {s n} (h : literal s = some n) : 0 ≤ n ∧ n < 2^31 := by
  unfold literal at h
  simp [Option.bind_eq_some_iff] at h
  split at h <;> simp_all [guard] <;> omega

/-! Evaluation of Cabs, with no Elab environment, typed tree or stamps. -/

def sourceUnary (op : unary_operator) (x : Int32) : Option Int32 :=
  match op with
  | .PLUS => some x
  | .MINUS => some (I32.neg x)
  | .BNOT => some (I32.not x)
  | .NOT => some (I32.notbool x)
  | _ => none

def sourceBinary (op : binary_operator) (x : Int32) (rhs : Unit → Option Int32) :
    Option Int32 :=
  match op with
  | .ADD => (fun y => I32.add x y) <$> rhs ()
  | .SUB => (fun y => I32.sub x y) <$> rhs ()
  | .MUL => (fun y => I32.mul x y) <$> rhs ()
  | .BAND => (fun y => I32.and x y) <$> rhs ()
  | .BOR => (fun y => I32.or x y) <$> rhs ()
  | .XOR => (fun y => I32.xor x y) <$> rhs ()
  | .EQ => (fun y => CSemantics.boolInt (I32.cmp .Ceq x y)) <$> rhs ()
  | .NE => (fun y => CSemantics.boolInt (I32.cmp .Cne x y)) <$> rhs ()
  | .LT => (fun y => CSemantics.boolInt (I32.cmp .Clt x y)) <$> rhs ()
  | .GT => (fun y => CSemantics.boolInt (I32.cmp .Cgt x y)) <$> rhs ()
  | .LE => (fun y => CSemantics.boolInt (I32.cmp .Cle x y)) <$> rhs ()
  | .GE => (fun y => CSemantics.boolInt (I32.cmp .Cge x y)) <$> rhs ()
  | .DIV | .MOD => do
      let y ← rhs ()
      if y == I32.zero || (x == I32.repr I32.min_signed && y == I32.mone) then none
      else return if op matches .DIV then I32.divs x y else I32.mods x y
  | .SHL | .SHR => do
      let y ← rhs ()
      if I32.ltu y I32.iwordsize then
        return if op matches .SHL then I32.shl x y else I32.shr x y
      else none
  | .AND =>
      if x == I32.zero then some I32.zero
      else (fun y => CSemantics.boolInt (y != I32.zero)) <$> rhs ()
  | .OR =>
      if x != I32.zero then some I32.one
      else (fun y => CSemantics.boolInt (y != I32.zero)) <$> rhs ()
  | .COMMA => rhs ()
  | _ => none

def evalExpr (ρ : String → Option Int32) : expression → Option Int32
  | .CONSTANT (.CONST_INT s) => I32.repr <$> literal s
  | .VARIABLE x => ρ x
  | .UNARY op a => do sourceUnary op (← evalExpr ρ a)
  | .BINARY op a b => do sourceBinary op (← evalExpr ρ a) (fun _ => evalExpr ρ b)
  | .QUESTION c a b => do
      if (← evalExpr ρ c) == I32.zero then evalExpr ρ b else evalExpr ρ a
  | .CAST ([.SpecType .Tint], .JUSTBASE) (.SINGLE_INIT a) => evalExpr ρ a
  | _ => none

theorem unary_preserved {op op'} (h : unaryOp op = some op') (x : Int32) :
    sourceUnary op x = CSemantics.unary op' x := by
  cases op <;> simp [unaryOp] at h <;> subst op' <;> rfl

theorem binary_preserved {op op'} (h : binaryOp op = some op') (x : Int32)
    (rhs : Unit → Option Int32) :
    sourceBinary op x rhs = CSemantics.binary op' x rhs := by
  cases op <;> simp [binaryOp] at h <;> subst op'
  all_goals cases he : rhs () <;> simp [sourceBinary, CSemantics.binary, he] <;> rfl

def Agree (Γ : Scope) (ρ : String → Option Int32) (σ : Nat → Option Int32) : Prop :=
  ∀ x id, resolve Γ x = some id → ρ x = σ id.stamp

theorem IntExpr.eval_eq {Γ s t} (h : IntExpr Γ s t)
    {ρ : String → Option Int32} {σ : Nat → Option Int32} (env : Agree Γ ρ σ) :
    evalExpr ρ s = CSemantics.evalExp σ t := by
  induction h with
  | const h => simp [evalExpr, CSemantics.evalExp, h]
  | var h => simpa [evalExpr, CSemantics.evalExp, intTy] using env _ _ h
  | unary h _ ih => simp [evalExpr, CSemantics.evalExp, ih, unary_preserved h]
  | binary h _ _ iha ihb =>
      simp [evalExpr, CSemantics.evalExp, iha, ihb, binary_preserved h]
  | cond _ _ _ ihc iha ihb => simp [evalExpr, CSemantics.evalExp, ihc, iha, ihb]
  | cast _ ih => simpa [evalExpr, CSemantics.evalExp, intTy] using ih

end LCC.Cparser.ElabProof
