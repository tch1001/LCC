/-
  Read LCC's x86-64 AT&T instructions without calling the printer.  Interpret
  operand order, widths and grouped sequences, resolve local/global names,
  and read immediates from literal pool data when necessary.
-/
import LCC.X86.ATT

namespace LCC.ATT

open Asm

/-- The ambiguity left by erasure of types and grouping of instructions.
    These hints carry no opcode, condition, register, immediate, memory
    operand, branch target, jump-table element or literal value. -/
inductive Hint where
  | plain
  | wide        -- movl as a zero-extending move of a long
  | saved       -- untyped register save/restore (Many64)
  | zero        -- self-xor idiom, as opposed to binary xor
  | single      -- self-xorpd used to construct single zero
  | transfer (sg : Signature)
  | bind (label : Asm.label)
  | set
  | compound
  | table (size : Nat)
  deriving DecidableEq, Repr

def hint : Instruction → Hint
  | .Pmovq_ri _ _ => .wide
  | .Pmov_rm_a .. | .Pmov_mr_a .. | .Pmovsd_fm_a .. | .Pmovsd_mf_a .. => .saved
  | .Pxorl_r .. | .Pxorq_r .. => .zero
  | .Pxorps_f .. => .single
  | .Pcall_s _ sg | .Pcall_r _ sg | .Pjmp_s _ sg | .Pjmp_r _ sg => .transfer sg
  | .Plabel l => .bind l
  | .Psetcc .. => .set
  | .Pjcc2 .. => .compound
  | .Pjmptbl _ tbl => .table tbl.length
  | _ => .plain

def arity : Hint → Nat
  | .set => 2
  | .compound => 3
  | .table _ => 4
  | _ => 1

structure Context where
  names : Symbols := []
  plt : Ident → Bool := fun _ => false
  labels : List (String × Asm.label) := []
  words : List (String × Int32) := []
  quads : List (String × Int64) := []
  tables : List (String × List Asm.label) := []

/-- Restrict ignored comments to a single numerical float annotation. -/
def uncomment (s : String) : Option String := do
  match s.splitOn " # " with
  | [body] => return body
  | [body, comment] =>
    guard (!comment.isEmpty && comment.toList.all fun c =>
      c.isDigit || "einfan+-.".toList.contains c)
    return body
  | _ => none

/-- The printer always separates operands with comma-space and never puts
    a space after a comma inside a regular address. The jump-table load is
    a special case, handled separately below. -/
def fields (s : String) : Option (String × List String) := do
  let line ← uncomment s
  let mnemonic :: args := ((line.replace "\t" " ").splitOn " ").filter (!·.isEmpty) | none
  if args.isEmpty then return (mnemonic, [])
  return (mnemonic, (String.intercalate " " args).splitOn ", ")

private def rip (s : String) := before "(%rip)" s

private def longSource (ctx : Context) (s : String) : Option Int64 := do
  if s.startsWith "$" then
    return I64.repr (← signed32 (← after "$" s))
  ctx.quads.lookup (← rip s)

private def transfer (ctx : Context) (sg : Signature) (op target : String) :
    Option Instruction := do
  guard (op == "jmp" || op == "call")
  if let some reg := after "*" target then
    let r ← gpr .quad reg
    return if op == "call" then .Pcall_r r sg else .Pjmp_r r sg
  let plt := target.endsWith "@PLT"
  let name := if plt then (target.dropEnd 4).toString else target
  let id ← ctx.names.lookup name
  guard (plt == ctx.plt id)
  return if op == "call" then .Pcall_s id sg else .Pjmp_s id sg

private def unary (ctx : Context) (h : Hint) (op x : String) : Option Instruction := do
  if let .transfer sg := h then return ← transfer ctx sg op x
  match op with
  | ".cfi_adjust_cfa_offset" => return .Pcfi_adjust (I32.repr (← signed32 x))
  | "rep" => guard (x == "movsl"); return .Prep_movsl
  | "fldl" => return .Pfldl_m (← address ctx.names x)
  | "fstpl" => return .Pfstpl_m (← address ctx.names x)
  | "flds" => return .Pflds_m (← address ctx.names x)
  | "fstps" => return .Pfstps_m (← address ctx.names x)
  | "negl" => return .Pnegl (← gpr .long x)
  | "negq" => return .Pnegq (← gpr .quad x)
  | "notl" => return .Pnotl (← gpr .long x)
  | "notq" => return .Pnotq (← gpr .quad x)
  | "imull" => return .Pimull_r (← gpr .long x)
  | "imulq" => return .Pimulq_r (← gpr .quad x)
  | "mull" => return .Pmull_r (← gpr .long x)
  | "mulq" => return .Pmulq_r (← gpr .quad x)
  | "divl" => return .Pdivl (← gpr .long x)
  | "divq" => return .Pdivq (← gpr .quad x)
  | "idivl" => return .Pidivl (← gpr .long x)
  | "idivq" => return .Pidivq (← gpr .quad x)
  | "bswap" =>
    if let some r := gpr .quad x then return .Pbswap64 r
    return .Pbswap32 (← gpr .long x)
  | "jmp" => return .Pjmp_l (← ctx.labels.lookup x)
  | _ => return .Pjcc (← cond (← after "j" op)) (← ctx.labels.lookup x)

private def movl (ctx : Context) (h : Hint) (s d : String) : Option Instruction := do
  if let some rd := gpr .long d then
    if s.startsWith "$" then
      if h == .wide then
        let n ← bounded 0 4294967295 (← decimal (← after "$" s))
        return .Pmovq_ri rd (I64.repr n)
      return .Pmovl_ri rd (← imm32 s)
    if let some rs := gpr .long s then return .Pmovzl_rr rd rs
    return .Pmovl_rm rd (← address ctx.names s)
  return .Pmovl_mr (← address ctx.names d) (← gpr .long s)

private def movq (ctx : Context) (h : Hint) (s d : String) : Option Instruction := do
  if let some rd := gpr .quad d then
    if s.startsWith "$" then return .Pmovq_ri rd (I64.repr (← signed32 (← after "$" s)))
    if let some rs := gpr .quad s then return .Pmov_rr rd rs
    if let some rs := xmm s then return .Pmovq_rf rd rs
    if let some name := before "@GOTPCREL(%rip)" s then return .Pmov_rs rd (← ctx.names.lookup name)
    let a ← address ctx.names s
    return if h == .saved then .Pmov_rm_a rd a else .Pmovq_rm rd a
  if let some rd := xmm d then return .Pmovsq_rm rd (← address ctx.names s)
  let a ← address ctx.names d
  if let some rs := xmm s then return .Pmovsq_mr a rs
  let rs ← gpr .quad s
  return if h == .saved then .Pmov_mr_a a rs else .Pmovq_mr a rs

private def movsd (ctx : Context) (h : Hint) (s d : String) : Option Instruction := do
  if let some rd := xmm d then
    if let some n := (rip s).bind (ctx.quads.lookup ·) then return .Pmovsd_fi rd (Float.of_bits n)
    let a ← address ctx.names s
    return if h == .saved then .Pmovsd_fm_a rd a else .Pmovsd_fm rd a
  let rs ← xmm s
  let a ← address ctx.names d
  return if h == .saved then .Pmovsd_mf_a a rs else .Pmovsd_mf a rs

private def extend (ctx : Context) (s d : String) (w : Width)
    (rr : Ireg → Ireg → Instruction) (rm : Ireg → Addrmode → Instruction) :
    Option Instruction := do
  let rd ← gpr .long d
  if let some rs := gpr w s then return rr rd rs
  return rm rd (← address ctx.names s)

private def binL (s d : String) (rr : Ireg → Ireg → Instruction)
    (ri : Ireg → Int32 → Instruction) : Option Instruction := do
  let rd ← gpr .long d
  if let some rs := gpr .long s then return rr rd rs
  return ri rd (← imm32 s)

private def binQ (ctx : Context) (s d : String) (rr : Ireg → Ireg → Instruction)
    (ri : Ireg → Int64 → Instruction) : Option Instruction := do
  let rd ← gpr .quad d
  if let some rs := gpr .quad s then return rr rd rs
  return ri rd (← longSource ctx s)

private def shift (s d : String) (w : Width)
    (rcl : Ireg → Instruction) (ri : Ireg → Int32 → Instruction) : Option Instruction := do
  let rd ← gpr w d
  if s == "%cl" then return rcl rd
  return ri rd (← imm8 s)

private def arith (ctx : Context) (h : Hint) (op s d : String) : Option Instruction := do
  match op with
  | "leal" => return .Pleal (← gpr .long d) (← address ctx.names s .long)
  | "leaq" => return .Pleaq (← gpr .quad d) (← address ctx.names s)
  | "addl" =>
    if (gpr .long d).isSome then return ← binL s d .Paddl_rr .Paddl_ri
    return .Paddl_mi (← address ctx.names d) (← imm32 s)
  | "adcl" => binL s d .Padcl_rr .Padcl_ri
  | "addq" => return .Paddq_ri (← gpr .quad d) (← longSource ctx s)
  | "subl" => binL s d .Psubl_rr .Psubl_ri
  | "subq" => binQ ctx s d .Psubq_rr .Psubq_ri
  | "sbbl" => return .Psbbl_rr (← gpr .long d) (← gpr .long s)
  | "imull" => binL s d .Pimull_rr .Pimull_ri
  | "imulq" => binQ ctx s d .Pimulq_rr .Pimulq_ri
  | "andl" => binL s d .Pandl_rr .Pandl_ri
  | "andq" => binQ ctx s d .Pandq_rr .Pandq_ri
  | "orl" => binL s d .Porl_rr .Porl_ri
  | "orq" => binQ ctx s d .Porq_rr .Porq_ri
  | "xorl" =>
    if h == .zero && s == d then return .Pxorl_r (← gpr .long d)
    binL s d .Pxorl_rr .Pxorl_ri
  | "xorq" =>
    if h == .zero && s == d then return .Pxorq_r (← gpr .quad d)
    binQ ctx s d .Pxorq_rr .Pxorq_ri
  | "cmpl" => binL s d .Pcmpl_rr .Pcmpl_ri
  | "cmpq" => binQ ctx s d .Pcmpq_rr .Pcmpq_ri
  | "testl" => binL s d .Ptestl_rr .Ptestl_ri
  | "testq" => return .Ptestq_rr (← gpr .quad d) (← gpr .quad s)
  | "sall" => shift s d .long .Psall_rcl .Psall_ri
  | "salq" => shift s d .quad .Psalq_rcl .Psalq_ri
  | "shrl" => shift s d .long .Pshrl_rcl .Pshrl_ri
  | "shrq" => shift s d .quad .Pshrq_rcl .Pshrq_ri
  | "sarl" => shift s d .long .Psarl_rcl .Psarl_ri
  | "sarq" => shift s d .quad .Psarq_rcl .Psarq_ri
  | "rorl" => return .Prorl_ri (← gpr .long d) (← imm8 s)
  | "rorq" => return .Prorq_ri (← gpr .quad d) (← imm8 s)
  | "rolw" => guard (s == "$8"); return .Pbswap16 (← gpr .word d)
  | "bsfl" => return .Pbsfl (← gpr .long d) (← gpr .long s)
  | "bsfq" => return .Pbsfq (← gpr .quad d) (← gpr .quad s)
  | "bsrl" => return .Pbsrl (← gpr .long d) (← gpr .long s)
  | "bsrq" => return .Pbsrq (← gpr .quad d) (← gpr .quad s)
  | _ => return .Pcmov (← cond (← after "cmov" op)) (← gpr .quad d) (← gpr .quad s)

private def floatBin (h : Hint) (op s : String) (rd : Freg) : Option Instruction := do
  match op, s with
  | "xorpd", "__negd_mask(%rip)" => return .Pnegd rd
  | "xorpd", "__negs_mask(%rip)" => return .Pnegs rd
  | "andpd", "__absd_mask(%rip)" => return .Pabsd rd
  | "andpd", "__abss_mask(%rip)" => return .Pabss rd
  | _, _ => pure ()
  let rs ← xmm s
  match op with
  | "movapd" => return .Pmovsd_ff rd rs
  | "cvtsd2ss" => return .Pcvtsd2ss_ff rd rs
  | "cvtss2sd" => return .Pcvtss2sd_ff rd rs
  | "addsd" => return .Paddd_ff rd rs
  | "subsd" => return .Psubd_ff rd rs
  | "mulsd" => return .Pmuld_ff rd rs
  | "divsd" => return .Pdivd_ff rd rs
  | "comisd" => return .Pcomisd_ff rd rs
  | "addss" => return .Padds_ff rd rs
  | "subss" => return .Psubs_ff rd rs
  | "mulss" => return .Pmuls_ff rd rs
  | "divss" => return .Pdivs_ff rd rs
  | "comiss" => return .Pcomiss_ff rd rs
  | "maxsd" => return .Pmaxsd rd rs
  | "minsd" => return .Pminsd rd rs
  | "sqrtsd" => return .Psqrtsd rd rs
  | "xorpd" =>
    guard (rd == rs)
    return if h == .single then .Pxorps_f rd else .Pxorpd_f rd
  | _ => none

private def binary (ctx : Context) (h : Hint) (op s d : String) : Option Instruction := do
  match op with
  | "movb" =>
    if let some rd := gpr .byte d then return .Pmovb_rm rd (← address ctx.names s)
    return .Pmovb_mr (← address ctx.names d) (← gpr .byte s)
  | "movw" =>
    if let some rd := gpr .word d then return .Pmovw_rm rd (← address ctx.names s)
    return .Pmovw_mr (← address ctx.names d) (← gpr .word s)
  | "movl" => movl ctx h s d
  | "movq" => movq ctx h s d
  | "movabsq" => return .Pmovq_ri (← gpr .quad d) (← imm64 s)
  | "movsd" => movsd ctx h s d
  | "movss" =>
    if let some rd := xmm d then
      if let some n := (rip s).bind (ctx.words.lookup ·) then return .Pmovss_fi rd (Float32'.of_bits n)
      return .Pmovss_fm rd (← address ctx.names s)
    return .Pmovss_mf (← address ctx.names d) (← xmm s)
  | "movzbl" => extend ctx s d .byte .Pmovzb_rr .Pmovzb_rm
  | "movsbl" => extend ctx s d .byte .Pmovsb_rr .Pmovsb_rm
  | "movzwl" => extend ctx s d .word .Pmovzw_rr .Pmovzw_rm
  | "movswl" => extend ctx s d .word .Pmovsw_rr .Pmovsw_rm
  | "movslq" => return .Pmovsl_rr (← gpr .quad d) (← gpr .long s)
  | "cvtsi2sd" => return .Pcvtsi2sd_fr (← xmm d) (← gpr .long s)
  | "cvtsi2sdq" => return .Pcvtsl2sd_fr (← xmm d) (← gpr .quad s)
  | "cvtsi2ss" => return .Pcvtsi2ss_fr (← xmm d) (← gpr .long s)
  | "cvtsi2ssq" => return .Pcvtsl2ss_fr (← xmm d) (← gpr .quad s)
  | "cvttsd2si" =>
    if let some rd := gpr .quad d then return .Pcvttsd2sl_rf rd (← xmm s)
    return .Pcvttsd2si_rf (← gpr .long d) (← xmm s)
  | "cvttss2si" =>
    if let some rd := gpr .quad d then return .Pcvttss2sl_rf rd (← xmm s)
    return .Pcvttss2si_rf (← gpr .long d) (← xmm s)
  | _ =>
    if let some rd := xmm d then return ← floatBin h op s rd
    arith ctx h op s d

private def ternary (op a b d : String) : Option Instruction := do
  if op == "shldl" then return .Pshld_ri (← gpr .long d) (← gpr .long b) (← imm8 a)
  let rd ← xmm d
  let r₁ ← xmm b
  let r₂ ← xmm a
  match op with
  | "vfmadd132sd" => return .Pfmadd132 rd r₁ r₂
  | "vfmadd213sd" => return .Pfmadd213 rd r₁ r₂
  | "vfmadd231sd" => return .Pfmadd231 rd r₁ r₂
  | "vfmsub132sd" => return .Pfmsub132 rd r₁ r₂
  | "vfmsub213sd" => return .Pfmsub213 rd r₁ r₂
  | "vfmsub231sd" => return .Pfmsub231 rd r₁ r₂
  | "vfnmadd132sd" => return .Pfnmadd132 rd r₁ r₂
  | "vfnmadd213sd" => return .Pfnmadd213 rd r₁ r₂
  | "vfnmadd231sd" => return .Pfnmadd231 rd r₁ r₂
  | "vfnmsub132sd" => return .Pfnmsub132 rd r₁ r₂
  | "vfnmsub213sd" => return .Pfnmsub213 rd r₁ r₂
  | "vfnmsub231sd" => return .Pfnmsub231 rd r₁ r₂
  | _ => none

private def singleLine (ctx : Context) (h : Hint) (s : String) : Option Instruction := do
  if let .bind _ := h then return .Plabel (← ctx.labels.lookup (← before ":" s))
  match ← fields s with
  | ("cltd", []) => return .Pcltd
  | ("cqto", []) => return .Pcqto
  | ("movsb", []) => return .Pmovsb
  | ("movsw", []) => return .Pmovsw
  | ("nop", []) => return .Pnop
  | ("ret", []) => return .Pret
  | (op, [x]) => unary ctx h op x
  | (op, [s, d]) => binary ctx h op s d
  | (op, [a, b, d]) => ternary op a b d
  | _ => none

private def tableJump (ctx : Context) (a b c d : String) : Option Instruction := do
  let ("leaq", [addr, base]) ← fields a | none
  let targets ← ctx.tables.lookup (← rip addr)
  let ("movslq", [left, idx, "4)", tmp]) ← fields b | none
  let ("addq", [rs, rd]) ← fields c | none
  let ("jmp", [jump]) ← fields d | none
  guard (left == "(" ++ base && rs == tmp && rd == base && jump == "*" ++ base)
  let r ← gpr .quad idx
  guard (r != .RSP)
  guard ((base, tmp) == (if r == .RAX then ("%rdx", "%rax") else ("%rax", "%rdx")))
  return .Pjmptbl r targets

/-- Multi-instruction patterns require all intermediate uses to agree,
    including branch skip labels and the temporary registers of a jump table. -/
private def candidate (ctx : Context) (h : Hint) (ls : List String) : Option Instruction := do
  match ls with
    | [a] => singleLine ctx h a
    | [a, b] => do
      let (op, [reg]) ← fields a | none
      let ("movzbl", [src, dst]) ← fields b | none
      let rd ← gpr .byte reg
      guard (src == reg && gpr .long dst == some rd)
      return Instruction.Psetcc (← cond (← after "set" op)) rd
    | [a, b, c] => do
      let (op, [skip]) ← fields a | none
      let (op', [target]) ← fields b | none
      guard (c == skip ++ ":" && localName skip && (ctx.labels.lookup skip).isNone)
      let c₁ ← cond (← after "j" op)
      let c₂ ← cond (← after "j" op')
      return Instruction.Pjcc2 (negate c₁) c₂ (← ctx.labels.lookup target)
    | [a, b, c, d] => tableJump ctx a b c d
    | _ => none


def instruction (ctx : Context) (h : Hint) (ls : List String) : Option Instruction :=
  match candidate ctx h ls with
  | none => none
  | some i => if hint i = h ∧ ls.length = arity h then some i else none

theorem instruction_shape {ctx : Context} {h : Hint} {ls : List String} {i : Instruction}
    (hi : instruction ctx h ls = some i) :
    hint i = h ∧ ls.length = arity h := by
  unfold instruction at hi
  split at hi
  · contradiction
  · split at hi
    · cases hi
      assumption
    · contradiction

/-- Read exactly the supplied body, failing on an incomplete final sequence
    or on an extra line. -/
def readCode (ctx : Context) : List Hint → List String → Option Asm.code
  | [], ls => if ls = [] then some [] else none
  | h :: hs, ls => do
    let i ← instruction ctx h (ls.take (arity h))
    let rest ← readCode ctx hs (ls.drop (arity h))
    return i :: rest

/-- A declarative partition of an entire assembly body into contiguous
    groups of lines. Group order and instruction order must agree. -/
inductive Reads (ctx : Context) : List String → Asm.code → Prop where
  | nil : Reads ctx [] []
  | cons {chunk ls i code}
      (one : instruction ctx (hint i) chunk = some i)
      (rest : Reads ctx ls code) : Reads ctx (chunk ++ ls) (i :: code)

theorem readCode_sound {ctx : Context} {hs : List Hint} {ls : List String} {code : Asm.code}
    (h : readCode ctx hs ls = some code) :
    Reads ctx ls code ∧ code.map hint = hs := by
  induction hs generalizing ls code with
  | nil =>
    simp [readCode] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.nil, rfl⟩
  | cons x xs ih =>
    rw [readCode] at h
    obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hr, he⟩ := Option.bind_eq_some_iff.mp h
    change some (i :: rest) = some code at he
    cases he
    have hx := (instruction_shape hi).1
    obtain ⟨hrs, hmap⟩ := ih hr
    constructor
    · have ht := Reads.cons (chunk := ls.take (arity x)) (i := i)
          (by rw [hx]; exact hi) hrs
      rwa [List.take_append_drop] at ht
    · simp [hx, hmap]

theorem Reads.complete {ctx : Context} {ls : List String} {code : Asm.code}
    (h : Reads ctx ls code) : readCode ctx (code.map hint) ls = some code := by
  induction h with
  | nil => rfl
  | @cons chunk ls i code hi _ ih =>
    have len := (instruction_shape hi).2
    simp [readCode, ← len, hi, ih]

theorem Reads.unique {ctx : Context} {ls : List String} {a b : Asm.code}
    (ha : Reads ctx ls a) (hb : Reads ctx ls b) (h : a.map hint = b.map hint) :
    a = b := by
  have ha' := ha.complete
  rw [h, hb.complete] at ha'
  exact Option.some.inj ha'.symm

/-- Any instruction fetched by index in a recovered body has a concrete
    occurrence in its text, preceded by precisely the preceding code. -/
theorem Reads.fetch {ctx : Context} {ls : List String} {code : Asm.code}
    (h : Reads ctx ls code) {n : Nat} {i : Instruction} (hi : code[n]? = some i) :
    ∃ pre chunk post, ls = pre ++ chunk ++ post ∧
      Reads ctx pre (code.take n) ∧ instruction ctx (hint i) chunk = some i ∧
      Reads ctx post (code.drop (n + 1)) := by
  induction h generalizing n with
  | nil => simp at hi
  | @cons head tail j rest hj ht ih =>
    cases n with
    | zero =>
      simp at hi
      subst j
      exact ⟨[], head, tail, rfl, .nil, hj, ht⟩
    | succ n =>
      obtain ⟨pre, chunk, post, rfl, hp, hck, hs⟩ := ih (n := n) (by simpa using hi)
      exact ⟨head ++ pre, chunk, post, by simp [List.append_assoc], .cons hj hp, hck, hs⟩

end LCC.ATT
