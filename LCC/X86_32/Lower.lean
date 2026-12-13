/-
  LCC — Lean C Compiler
  Fail-closed scalar Cminor leaf lowering for x86_32-linux and x86_32-bsd.
  No pointer operations, globals, loads, calls, floating-point environment
  changes or dependence on the core compiler's 64-bit layout.
-/
import LCC.Backend.Cminor
import LCC.X86_32.Asm

namespace LCC.X86_32

def select : Cminor.BinaryOperation → Option Arithmetic
  | .Oadd => some .addl
  | .Osub => some .subl
  | .Omul => some .imull
  | .Oand => some .andl
  | .Oor => some .orl
  | .Oxor => some .xorl
  | .Oaddfs => some .addss
  | .Osubfs => some .subss
  | .Omulfs => some .mulss
  | .Odivfs => some .divss
  | .Oaddf => some .addsd
  | .Osubf => some .subsd
  | .Omulf => some .mulsd
  | .Odivf => some .divsd
  | _ => none

/-- Source type, result type and instruction sequence. Narrowing a split
    long to int simply forgets EDX. Floating-to-integer casts are partial
    in Cminor and stay outside this total scalar evaluator. -/
def convert : Cminor.UnaryOperation → Option (Typ × Typ × Code)
  | .Ocast8unsigned => some (.Tint, .Tint, [.movzbl])
  | .Ocast8signed => some (.Tint, .Tint, [.movsbl])
  | .Ocast16unsigned => some (.Tint, .Tint, [.movzwl])
  | .Ocast16signed => some (.Tint, .Tint, [.movswl])
  | .Onegint => some (.Tint, .Tint, [.negA])
  | .Onotint => some (.Tint, .Tint, [.notA])
  | .Onegl => some (.Tlong, .Tlong, [.negA, .adcZeroD, .negD])
  | .Onotl => some (.Tlong, .Tlong, [.notA, .notD])
  | .Ointoflong => some (.Tlong, .Tint, [])
  | .Olongofint => some (.Tint, .Tlong, [.cltd])
  | .Olongofintu => some (.Tint, .Tlong, [.constD I32.zero])
  | .Osingleoffloat => some (.Tfloat, .Tsingle, [.cvtsd2ss])
  | .Ofloatofsingle => some (.Tsingle, .Tfloat, [.cvtss2sd])
  | .Ofloatofint => some (.Tint, .Tfloat, [.cvtsi2sd])
  | .Osingleofint => some (.Tint, .Tsingle, [.cvtsi2ss])
  | _ => none

def constant : Cminor.Constant → Option Scalar
  | .Ointconst x => some (.int x)
  | .Olongconst x => some (.long x)
  | .Osingleconst x => some (.single x)
  | .Ofloatconst x => some (.double x)
  | _ => none

def literal : Scalar → Code
  | .int x => [.constA x]
  | .long x => [.constA (I64.loword x), .constD (I64.hiword x)]
  | .single x => [.sub8, .constA (Float32'.to_bits x), .storeA, .loadS 0, .add8]
  | .double x =>
    let b := Float.to_bits x
    [.sub8, .constA (I64.loword b), .constD (I64.hiword b), .storeA, .storeD,
     .loadF 0, .add8]

def load (n : Nat) : Typ → Code
  | .Tint => [.loadA n]
  | .Tlong => [.loadA n, .loadD (n + 1)]
  | .Tsingle => [.loadS n]
  | .Tfloat => [.loadF n]
  | .Tany32 | .Tany64 => []  -- rejected before lowering

/-- First match, as in Cminor.set_params. -/
def argument (x : Ident) : List Ident → List Typ → Nat → Option (Typ × Code)
  | id :: ids, t :: ts, n =>
    if id = x then some (t, load n t)
    else argument x ids ts (n + (slot_typesize t).toNat)
  | _, _, _ => none

def spill : Typ → Code
  | .Tlong => [.sub8, .storeA, .storeD]
  | .Tsingle => [.sub8, .storeS]
  | .Tfloat => [.sub8, .storeF]
  | _ => [.sub8, .storeA]

def reload : Typ → Code
  | .Tsingle => [.reloadS, .add8]
  | .Tfloat => [.reloadF, .add8]
  | _ => [.loadC, .add8]

/-- Execute the low word first. The MOV between ADD/SUB and ADC/SBB
    preserves carry. Releasing the temporary pair with ADD must wait. -/
def splitOp (low : Arithmetic) (high : Insn) : Code :=
  [.loadC, .arith low, .loadHighC, high, .add8]

/-- Use EDX for the first cross product, ECX for the second. Their sum
    can overwrite the right high word, now dead. MUL then writes both EDX
    and EAX, so the saved contribution is added back into EDX afterwards. -/
def splitMul : Code :=
  [.loadC, .imulD, .loadHighC, .imulC, .addD, .storeD, .loadC, .mulAC,
   .loadHighC, .addD, .add8]

/-- Unordered comparisons set ZF, CF and PF. Equality needs parity clear,
    while inequality includes unordered. Above/above-or-equal reject NaNs. -/
def fpCombine : Comparison → Code
  | .Ceq => [.setcc .Cond_e, .setccC .Cond_np, .arith .andl]
  | .Cne => [.setcc .Cond_ne, .setccC .Cond_p, .arith .orl]
  | .Clt | .Cgt => [.setcc .Cond_a]
  | .Cle | .Cge => [.setcc .Cond_ae]

def reverseFP : Comparison → Bool
  | .Clt | .Cle => true
  | _ => false

def fpCompare (single : Bool) (c : Comparison) : Code :=
  let cmp := if single then
    (if reverseFP c then Insn.comissRev else .comiss)
    else (if reverseFP c then Insn.comisdRev else .comisd)
  cmp :: fpCombine c

def binaryResult : Cminor.BinaryOperation → Typ → Typ
  | .Ocmpf _, _ | .Ocmpfs _, _ => .Tint
  | _, t => t

def binary : Cminor.BinaryOperation → Option (Typ × Code)
  | .Ocmpf c => some (.Tfloat, reload .Tfloat ++ fpCompare false c)
  | .Ocmpfs c => some (.Tsingle, reload .Tsingle ++ fpCompare true c)
  | .Ocmp c => some (.Tint, [.loadC, .add8, .cmpl, .setcc (Asmgen.testcond_for_signed_comparison c)])
  | .Ocmpu c => some (.Tint, [.loadC, .add8, .cmpl, .setcc (Asmgen.testcond_for_unsigned_comparison c)])
  | .Oaddl => some (.Tlong, splitOp .addl .adcD)
  | .Osubl => some (.Tlong, splitOp .subl .sbbD)
  | .Omull => some (.Tlong, splitMul)
  | .Oandl => some (.Tlong, splitOp .andl .andD)
  | .Oorl => some (.Tlong, splitOp .orl .orD)
  | .Oxorl => some (.Tlong, splitOp .xorl .xorD)
  | op => do
    let i ← select op
    return (i.typ, reload i.typ ++ [.arith i])

def finish : Typ → Code
  | .Tsingle => [.sub8, .storeS, .flds, .add8]
  | .Tfloat => [.sub8, .storeF, .fldl, .add8]
  | _ => []

/-- Pure expressions may be evaluated right to left. Save the right operand
    below the return address while calculating the left one. The constant
    two-word stride works for both SSE2 precisions. -/
def lower (ids : List Ident) (ts : List Typ) : Nat → Cminor.Expr → Option (Typ × Code)
  | n, .Evar id => argument id ids ts n
  | _, .Econst c => do
    let x ← constant c
    return (x.typ, literal x)
  | n, .Eunop op a => do
    let (src, dst, insns) ← convert op
    let (ta, ca) ← lower ids ts n a
    if ta = src then return (dst, ca ++ insns) else none
  | n, .Ebinop op a b => do
    let (ty, insns) ← binary op
    let (tb, cb) ← lower ids ts n b
    let (ta, ca) ← lower ids ts (n + 2) a
    if ta = ty ∧ tb = ty then
      return (binaryResult op ty, cb ++ (spill ty ++ (ca ++ insns)))
    else none
  | _, _ => none

def scalarType : Xtype → Bool
  | .Xint | .Xlong | .Xfloat | .Xsingle => true
  | _ => false

/-- Reject a mismatched ABI, non-scalar signature or non-leaf body, as well
    as unencodable byte displacements. Stack offsets include the return PC. -/
def compile (f : Cminor.Function) : Option Function := do
  guard (f.fn_sig.sig_cc = cc_default)
  guard (f.fn_sig.sig_args.all scalarType && scalarType f.fn_sig.sig_res)
  guard (f.fn_params.length = f.fn_sig.sig_args.length)
  guard (f.fn_vars.isEmpty && f.fn_stackspace == 0)
  let .Sreturn (some e) := f.fn_body | none
  let (t, c) ← lower f.fn_params (proj_sig_args f.fn_sig) 1 e
  guard (t = proj_sig_res f.fn_sig)
  let code := c ++ finish t
  guard (code.all Insn.encodable)
  return ⟨f.fn_sig, code⟩

/-- The restricted code generator is independent of the top-level driver.
    Both supported systems use the same calling convention for scalars. -/
def compileTarget (target : Target) (f : Cminor.Function) : Option Function :=
  match target with
  | .x86_32 _ => compile f
  | _ => none

theorem compileTarget_domain {t : Target} {f : Cminor.Function} {g : Function}
    (h : compileTarget t f = some g) : ∃ sys : System, t = .x86_32 sys ∧ compile f = some g := by
  cases t <;> simp [compileTarget] at h
  exact ⟨_, rfl, h⟩

end LCC.X86_32
