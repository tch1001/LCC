/-
  Signed integer Cabs expressions to RISC-V. The only agreement check
  between the source and target adapters is on literal translation.
  The proof for each operation is uniform in the register widths and
  the expression's entire Cminor execution environment.
-/
import LCC.Driver.Integration.Candidate
import LCC.RISCV.CheckedMain

namespace LCC.Integration.RiscV

open Cparser RISCV
open RISCV.IntegerC (intTy)
variable {t : Model}

def unary : unary_operator → Bool
  | .PLUS | .MINUS | .BNOT => true
  | _ => false

def binary : binary_operator → Bool
  | .ADD | .SUB | .MUL | .BAND | .BOR | .XOR
  | .EQ | .NE | .LT | .GT | .LE | .GE => true
  | _ => false

def literal (t : Model) (s : String) : Bool :=
  match ElabProof.literal s, IntegerC.parseLiteral t s with
  | some n, some ⟨⟨.w, false⟩, .Econst (.Ointconst r)⟩ => r == I32.repr n
  | _, _ => false

def supported (t : Model) : expression → Bool
  | .CONSTANT (.CONST_INT s) => literal t s
  | .UNARY op x => unary op && supported t x
  | .BINARY op x y => binary op && supported t x && supported t y
  | _ => false

/-- Closed expressions do not depend on the target's global environment,
    stack, local variable bindings or memory. -/
def Constant (x : Cminor.Expr) (n : Int32) : Prop :=
  ∀ (target : Target) syms (sp : Target.Value target) vars mem,
    Target.Cminor.eval syms sp vars mem x = some (.int n)

def Accurate (t : Model) (e : expression) : Prop :=
  ∃ (x : Cminor.Expr) (n : Int32),
    IntegerC.expr t [] e = some ⟨intTy, x⟩ ∧
    (∀ ρ, ElabProof.evalExpr ρ e = some n) ∧ Constant x n

set_option maxHeartbeats 2000000 in
private theorem expr_const (s : String) :
    IntegerC.expr t [] (.CONSTANT (.CONST_INT s)) = IntegerC.parseLiteral t s := by
  rw [IntegerC.expr.eq_def]

private theorem expr_unary (op : unary_operator) (a : expression) :
    IntegerC.expr t [] (.UNARY op a) =
      (IntegerC.expr t [] a).bind (IntegerC.unary op) := by
  rw [IntegerC.expr.eq_def]
  rfl

private theorem expr_binary (op : binary_operator) (a b : expression) :
    IntegerC.expr t [] (.BINARY op a b) =
      (IntegerC.expr t [] a).bind (fun x => (IntegerC.expr t [] b).bind (IntegerC.binary op x)) := by
  rw [IntegerC.expr.eq_def]
  rfl

private theorem literal_sound {s : String} (h : literal t s) :
    Accurate t (.CONSTANT (.CONST_INT s)) := by
  unfold literal at h
  split at h
  · rename_i n r hs ht
    obtain rfl := eq_of_beq h
    exact ⟨.Econst (.Ointconst (I32.repr n)), I32.repr n, by rw [expr_const, ht]; rfl,
      fun _ => by rw [ElabProof.evalExpr, hs]; rfl, fun _ _ _ _ _ => rfl⟩
  · contradiction

private theorem unary_sound {op : unary_operator} (ok : unary op)
    {a : expression} (h : Accurate t a) : Accurate t (.UNARY op a) := by
  obtain ⟨x, n, ht, hs, hc⟩ := h
  cases op <;> simp [unary] at ok
  · exact ⟨.Eunop .Onegint x, I32.neg n, by rw [expr_unary, ht]; rfl,
      fun ρ => by rw [ElabProof.evalExpr, hs ρ]; rfl,
      fun _ _ _ _ _ => by rw [Target.Cminor.eval, hc]; rfl⟩
  · exact ⟨x, n, by rw [expr_unary, ht]; rfl,
      fun ρ => by rw [ElabProof.evalExpr, hs ρ]; rfl, hc⟩
  · exact ⟨.Eunop .Onotint x, I32.not n, by rw [expr_unary, ht]; rfl,
      fun ρ => by rw [ElabProof.evalExpr, hs ρ]; rfl,
      fun _ _ _ _ _ => by rw [Target.Cminor.eval, hc]; rfl⟩

private theorem cmp {T : Target} (n k : Int32) (c : Comparison) (m : T.Memory) :
    Target.Cminor.eval_binop (.Ocmp c) (.int n) (.int k) m =
      some (.int (CSemantics.boolInt (I32.cmp c n k))) := by
  change some (Target.Value.ofVal T (Val.of_optbool (some (I32.cmp c n k)))) = _
  cases I32.cmp c n k <;> rfl

private theorem binary_sound {op : binary_operator} (ok : binary op)
    {a b : expression} (ha : Accurate t a) (hb : Accurate t b) :
    Accurate t (.BINARY op a b) := by
  obtain ⟨x, n, tx, sx, hx⟩ := ha
  obtain ⟨y, k, ty, sy, hy⟩ := hb
  cases op <;> simp [binary] at ok
  case' ADD => refine ⟨.Ebinop .Oadd x y, I32.add n k, ?_, ?_, ?_⟩
  case' SUB => refine ⟨.Ebinop .Osub x y, I32.sub n k, ?_, ?_, ?_⟩
  case' MUL => refine ⟨.Ebinop .Omul x y, I32.mul n k, ?_, ?_, ?_⟩
  case' BAND => refine ⟨.Ebinop .Oand x y, I32.and n k, ?_, ?_, ?_⟩
  case' BOR => refine ⟨.Ebinop .Oor x y, I32.or n k, ?_, ?_, ?_⟩
  case' XOR => refine ⟨.Ebinop .Oxor x y, I32.xor n k, ?_, ?_, ?_⟩
  case' EQ => refine ⟨.Ebinop (.Ocmp .Ceq) x y, CSemantics.boolInt (I32.cmp .Ceq n k), ?_, ?_, ?_⟩
  case' NE => refine ⟨.Ebinop (.Ocmp .Cne) x y, CSemantics.boolInt (I32.cmp .Cne n k), ?_, ?_, ?_⟩
  case' LT => refine ⟨.Ebinop (.Ocmp .Clt) x y, CSemantics.boolInt (I32.cmp .Clt n k), ?_, ?_, ?_⟩
  case' GT => refine ⟨.Ebinop (.Ocmp .Cgt) x y, CSemantics.boolInt (I32.cmp .Cgt n k), ?_, ?_, ?_⟩
  case' LE => refine ⟨.Ebinop (.Ocmp .Cle) x y, CSemantics.boolInt (I32.cmp .Cle n k), ?_, ?_, ?_⟩
  case' GE => refine ⟨.Ebinop (.Ocmp .Cge) x y, CSemantics.boolInt (I32.cmp .Cge n k), ?_, ?_, ?_⟩
  all_goals first
    | rw [expr_binary, tx, ty]; rfl
    | intro ρ; rw [ElabProof.evalExpr, sx, sy]; rfl
    | intro T S sp V M; rw [Target.Cminor.eval, hx, hy]; first | rfl | exact cmp n k _ M

theorem supported_sound {a : expression} (h : supported t a) : Accurate t a := by
  induction a using supported.induct with
  | case1 s => exact literal_sound h
  | case2 op x ih =>
    simp only [supported, Bool.and_eq_true] at h
    exact unary_sound h.1 (ih h.2)
  | case3 op x y ihx ihy =>
    simp only [supported, Bool.and_eq_true] at h
    exact binary_sound h.1.1 (ihx h.1.2) (ihy h.2)
  | case4 => simp [supported] at h

private def unit (x : Cminor.Expr) : Cminor.program :=
  let fn : Cminor.Function := ⟨signature_main, [], [], 0, .Sreturn (some x)⟩
  ⟨[(.xH, .Gfun (.Internal fn))], [.xH], .xH⟩

open Target.Cminor in
/-- The translated integer entry actually runs to completion on every
    configured Cminor target. This theorem includes memory initialization,
    allocation, evaluation and deallocation of the main frame. -/
private theorem execute_unit {x : Cminor.Expr} {n : Int32}
    (c : Constant x n) (T : Target) : ∃ m, execute T (unit x) 2 = some (n, m) := by
  have init : (T.initMem (unit x)).isSome = true := by rfl
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp init
  let fn : Cminor.Function := ⟨signature_main, [], [], 0, .Sreturn (some x)⟩
  have start : initial T (unit x) = some (.Callstate (.Internal fn) [] .Kstop m) := by
    rw [initial, hm]
    rfl
  obtain ⟨m₁, block, alloc⟩ : ∃ m₁ block, Mem.alloc m 0 0 = (m₁, block) := ⟨_, _, rfl⟩
  have stack : readValue T (.Vptr block POfs.zero) = some (.ptr block 0) := by
    apply (readValue_iff ..).mpr
    cases T <;> rfl
  have val (ge : Cminor.genv) (env : Cminor.env) :
      evalIn T ge (.Vptr block POfs.zero) env m₁ x = some (.Vint n) := by
    rw [evalIn, stack, Option.bind_some, c]
    rfl
  have frame : popFrame m₁ (.Vptr block POfs.zero) 0 =
      some (Mem.unchecked_free m₁ block 0 0) := by rfl
  refine ⟨Mem.unchecked_free m₁ block 0 0, ?_⟩
  rw [execute, start, Option.bind_some]
  simp [runSilent, prepare, fn, signature_main, acceptArgs, alloc, val, frame, result, Cminor.call_cont]

/-- Only one signed int main with an explicit void parameter list. -/
def checkUnit (t : Model) : List definition → Bool
  | [.FUNDEF [.SpecType .Tint] (.Name "main" (.PROTO .JUSTBASE
      ([.PARAM [.SpecType .Tvoid] none .JUSTBASE [] _], false)) [] _) []
        (.BLOCK [.RETURN (some a) _] _) _] => supported t a
  | _ => false

private theorem unit_sound {name text : String} {ast : List definition} {p : Cminor.program}
    (hp : Parse.parse_preprocessed_text name text = .ok ast)
    (ok : checkUnit t ast)
    (hl : CheckedMain.lower t name text = some p) :
    ∃ (x : Cminor.Expr) (n : Int32), p = unit x ∧
      ElabProof.evalProgram ast = some n ∧ Constant x n := by
  unfold checkUnit at ok
  split at ok
  · obtain ⟨x, n, hx, hn, hc⟩ := supported_sound ok
    refine ⟨x, n, ?_, ?_, hc⟩
    · have ty : IntegerC.parseType t [.SpecType .Tint] = some intTy := by cases t <;> rfl
      have args : IntegerC.bind t [] = some ([], [], []) := by rfl
      simp [CheckedMain.lower, hp, Except.toOption, IntegerC.lowerFunction, ty, args, hx] at hl
      exact Option.some.inj hl.symm
    · simp [ElabProof.evalProgram, ElabProof.sourceBody, ElabProof.evalBlock,
        ElabProof.evalStmt, hn, ElabProof.seq, ElabProof.finish]
  · contradiction

variable {name text source : String} {ast : List definition} {artifact : CheckedMain.Artifact}

/-- This deliberately restricted lowering has the same Cminor meaning
    on all configured targets, irrespective of whether a machine backend
    exists for them. No successful execution is assumed. -/
theorem lower_sound {p : Cminor.program} (hp : Parse.parse_preprocessed_text name text = .ok ast)
    (ok : checkUnit t ast) (hl : CheckedMain.lower t name text = some p) :
    ∃ n, ElabProof.evalProgram ast = some n ∧ ∀ T,
      (∃ m, Target.Cminor.execute T p 2 = some (n, m)) ∧
      ∀ effects, ProgramBehaves (Target.Cminor.withEffects T effects p) (.Terminates E0 n) := by
  obtain ⟨x, n, rfl, src, hc⟩ := unit_sound hp ok hl
  refine ⟨n, src, ?_⟩
  intro T
  obtain ⟨m, he⟩ := execute_unit hc T
  exact ⟨⟨m, he⟩, fun effects => Target.Cminor.execute_sound effects he⟩

/-- On this syntax the actual IntegerC adapter, Cminor execution and
    grammar-based evaluator agree. There is no result-comparison test. -/
theorem adapter_sound (hp : Parse.parse_preprocessed_text name text = .ok ast)
    (ok : checkUnit t ast) (ha : CheckedMain.compile t name text = some artifact) :
    ElabProof.evalProgram ast = some artifact.result := by
  obtain ⟨p, hl, h⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨n, src, all⟩ := lower_sound hp ok hl
  obtain ⟨⟨r, m⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨_, hr⟩ := (all t.target).1
  cases Option.some.inj (he.symm.trans hr)
  exact src

/-- Raw C route via the actual checked RISC-V compiler. The check on
    Cabs excludes target-dependent types before calling the adapter. -/
def compile (t : Model) (env : Preprocess.Env) (name source : String) :
    Option CheckedMain.Artifact := do
  let text ← Preprocess.run env source
  let ast ← (Parse.parse_preprocessed_text name text).toOption
  if checkUnit t ast then CheckedMain.compile t name text else none

/-- Every accepted program returns the unique source value, sign extended
    to XLEN, for every initial register bank. The emitter is identified
    here but its assembly text is not interpreted by this theorem. -/
theorem sound {env : Preprocess.Env} (h : compile t env name source = some artifact) :
    SourceReturns env name source artifact.result ∧
    (∃ text ast, Preprocess.Translates env source text ∧
      Parse.parse_preprocessed_text name text = .ok ast ∧ checkUnit t ast ∧
      CheckedMain.lower t name text = some artifact.program) ∧
    compileEntry t artifact.program = some artifact.code ∧
    emitBlock t "main" artifact.code = some artifact.text ∧
    (∀ effects, ProgramBehaves (Target.Cminor.withEffects t.target effects artifact.program)
      (.Terminates E0 artifact.result)) ∧
    (∀ hw, Physical.run t artifact.code hw (.arg 0) = artifact.result.signExtend t.xlen) := by
  obtain ⟨text, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ast, hp', h⟩ := Option.bind_eq_some_iff.mp h
  have parsed : Parse.parse_preprocessed_text name text = .ok ast := by
    cases eq : Parse.parse_preprocessed_text name text <;> simp [eq, Except.toOption] at hp'
    rw [hp']
  split at h <;> try contradiction
  rename_i ok
  have trans := Preprocess.run_sound hp
  obtain ⟨lowered, result⟩ := CheckedMain.compile_correct h
  exact ⟨sourceReturns_parse_iff.mpr ⟨text, ast, trans, parsed, adapter_sound parsed ok h⟩,
    ⟨text, ast, trans, parsed, ok, lowered⟩, result⟩

end LCC.Integration.RiscV
