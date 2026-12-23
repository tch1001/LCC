/-
  A64 instruction words: the instructions that the compiler emits, their
  encoding, and a decoder.

  Field names and values follow the Arm Architecture Reference Manual,
  chapter C4. The decoder knows only the instructions below and is undefined
  on every other word.
-/

namespace LCC.AArch64.Machine

abbrev Reg := BitVec 5
abbrev Word := BitVec 32

/-! ## Splitting and joining bit fields -/

def parts (a b : Nat) (v : BitVec (a + b)) : BitVec a × BitVec b :=
  (v.extractLsb' b a, v.extractLsb' 0 b)

theorem parts_append {a b : Nat} (x : BitVec a) (y : BitVec b) : parts a b (x ++ y) = (x, y) := by
  simp [parts, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

theorem append_parts (a b : Nat) (v : BitVec (a + b)) : (parts a b v).1 ++ (parts a b v).2 = v :=
  BitVec.extractLsb'_append_extractLsb'

theorem parts_eq {a b : Nat} {v : BitVec (a + b)} {x : BitVec a} {y : BitVec b} (h : parts a b v = (x, y)) :
    v = x ++ y := by
  rw [← append_parts a b v, h]

/-- An instruction word cut at boundaries that suit all classes. -/
structure Fields where
  sf : BitVec 1       -- 31
  op : BitVec 2       -- 30:29
  cls : BitVec 5      -- 28:24
  t : BitVec 2        -- 23:22
  u : BitVec 1        -- 21
  m : BitVec 5        -- 20:16
  s : BitVec 6        -- 15:10
  n : BitVec 5        -- 9:5
  d : BitVec 5        -- 4:0
  deriving DecidableEq, Repr

def Fields.pack (f : Fields) : Word :=
  f.sf ++ (f.op ++ (f.cls ++ (f.t ++ (f.u ++ (f.m ++ (f.s ++ (f.n ++ f.d)))))))

def unpack (w : Word) : Fields :=
  let (sf, w) := parts 1 31 w
  let (op, w) := parts 2 29 w
  let (cls, w) := parts 5 24 w
  let (t, w) := parts 2 22 w
  let (u, w) := parts 1 21 w
  let (m, w) := parts 5 16 w
  let (s, w) := parts 6 10 w
  let (n, d) := parts 5 5 w
  ⟨sf, op, cls, t, u, m, s, n, d⟩

theorem unpack_pack (f : Fields) : unpack f.pack = f := by
  simp only [unpack, Fields.pack, parts_append]

theorem pack_unpack (w : Word) : (unpack w).pack = w := by
  simp only [unpack, Fields.pack]
  repeat rw [append_parts]

/-! ## Instructions -/

inductive Logic where
  | and | orr | eor | ands
  deriving DecidableEq, Repr

inductive Wide where
  | movn | movz | movk
  deriving DecidableEq, Repr

inductive Field where
  | sbfm | bfm | ubfm
  deriving DecidableEq, Repr

inductive Jump where
  | br | blr | ret
  deriving DecidableEq, Repr

/-- How a load or store with an immediate updates its base register. -/
inductive Index where
  | off | post | pre
  deriving DecidableEq, Repr

/-- Single-register loads and stores: size, register and extension. -/
inductive Access where
  | strb | ldrb | ldrsbx | ldrsbw
  | strh | ldrh | ldrshx | ldrshw
  | strw | ldrw | ldrsw
  | strx | ldrx
  | strs | ldrs | strd | ldrd
  deriving DecidableEq, Repr

inductive Alu2 where
  | udiv | sdiv | lslv | lsrv | asrv | rorv
  deriving DecidableEq, Repr

inductive Alu1 where
  | rbit | rev16 | rev | clz | cls
  deriving DecidableEq, Repr

inductive Mul where
  | madd (sf : Bool) | msub (sf : Bool) | smulh | umulh
  deriving DecidableEq, Repr

inductive Float1 where
  | mov (dbl : Bool) | abs (dbl : Bool) | neg (dbl : Bool) | sqrt (dbl : Bool) | toSingle | toDouble
  deriving DecidableEq, Repr

inductive Float2 where
  | mul | div | add | sub | max | min | nmul
  deriving DecidableEq, Repr

/-- `sf` selects 64-bit operands, `dbl` double precision. Register 31 is the
    zero register or the stack pointer, depending on the instruction. -/
inductive Inst where
  | adr (page : Bool) (imm : BitVec 21) (d : Reg)
  | addImm (sf sub flags shift : Bool) (imm : BitVec 12) (n d : Reg)
  | logicImm (sf : Bool) (op : Logic) (N : BitVec 1) (immr imms : BitVec 6) (n d : Reg)
  | moveWide (sf : Bool) (op : Wide) (hw : BitVec 2) (imm : BitVec 16) (d : Reg)
  | bitfield (sf : Bool) (op : Field) (N : BitVec 1) (immr imms : BitVec 6) (n d : Reg)
  | branchCond (cond : BitVec 4) (imm : BitVec 19)
  | branch (link : Bool) (imm : BitVec 26)
  | compareBranch (sf nonzero : Bool) (imm : BitVec 19) (t : Reg)
  | testBranch (nonzero : Bool) (bit : BitVec 6) (imm : BitVec 14) (t : Reg)
  | jump (op : Jump) (n : Reg)
  | nop
  | pair (idx : Index) (load : Bool) (imm : BitVec 7) (t2 n t : Reg)
  | memImm (a : Access) (imm : BitVec 12) (n t : Reg)
  | memIdx (a : Access) (idx : Index) (imm : BitVec 9) (n t : Reg)
  | memReg (a : Access) (m : Reg) (ext : BitVec 3) (scaled : Bool) (n t : Reg)
  | logicReg (sf : Bool) (op : Logic) (shift : BitVec 2) (invert : Bool) (m : Reg) (amount : BitVec 6) (n d : Reg)
  | addReg (sf sub flags : Bool) (shift : BitVec 2) (m : Reg) (amount : BitVec 6) (n d : Reg)
  | addExt (sf sub flags : Bool) (m : Reg) (ext : BitVec 3) (amount : BitVec 3) (n d : Reg)
  | select (sf inc : Bool) (m : Reg) (cond : BitVec 4) (n d : Reg)
  | alu2 (sf : Bool) (op : Alu2) (m n d : Reg)
  | alu1 (sf : Bool) (op : Alu1) (n d : Reg)
  | mul (op : Mul) (m a n d : Reg)
  | float1 (op : Float1) (n d : Reg)
  | float2 (dbl : Bool) (op : Float2) (m n d : Reg)
  | float3 (dbl negate sub : Bool) (m a n d : Reg)
  | floatCmp (dbl : Bool) (m n : Reg)
  | floatCmpZero (dbl : Bool) (n : Reg)
  | floatImm (dbl : Bool) (imm : BitVec 8) (d : Reg)
  | floatSelect (dbl : Bool) (m : Reg) (cond : BitVec 4) (n d : Reg)
  | floatOfInt (sf dbl unsigned : Bool) (n d : Reg)
  | intOfFloat (sf dbl unsigned : Bool) (n d : Reg)
  | floatOfBits (dbl : Bool) (n d : Reg)
  | bitsOfFloat (dbl : Bool) (n d : Reg)
  deriving DecidableEq, Repr

/-! ## Small tables -/

def bit (b : Bool) : BitVec 1 := BitVec.ofBool b
def flag (v : BitVec 1) : Bool := v == 1#1

def Logic.code : Logic → BitVec 2
  | .and => 0 | .orr => 1 | .eor => 2 | .ands => 3
def Logic.ofCode (v : BitVec 2) : Logic :=
  if v == 0 then .and else if v == 1 then .orr else if v == 2 then .eor else .ands

def Wide.code : Wide → BitVec 2
  | .movn => 0 | .movz => 2 | .movk => 3
def Wide.ofCode (v : BitVec 2) : Option Wide :=
  if v == 0 then some .movn else if v == 2 then some .movz else if v == 3 then some .movk else none

def Field.code : Field → BitVec 2
  | .sbfm => 0 | .bfm => 1 | .ubfm => 2
def Field.ofCode (v : BitVec 2) : Option Field :=
  if v == 0 then some .sbfm else if v == 1 then some .bfm else if v == 2 then some .ubfm else none

def Jump.code : Jump → BitVec 2
  | .br => 0 | .blr => 1 | .ret => 2
def Jump.ofCode (v : BitVec 2) : Option Jump :=
  if v == 0 then some .br else if v == 1 then some .blr else if v == 2 then some .ret else none

def Index.code : Index → BitVec 2
  | .off => 0 | .post => 1 | .pre => 3
def Index.ofCode (v : BitVec 2) : Option Index :=
  if v == 0 then some .off else if v == 1 then some .post else if v == 3 then some .pre else none

/-- Size (31:30), vector (26) and opc (23:22). -/
def Access.code : Access → BitVec 2 × BitVec 1 × BitVec 2
  | .strb => (0, 0, 0) | .ldrb => (0, 0, 1) | .ldrsbx => (0, 0, 2) | .ldrsbw => (0, 0, 3)
  | .strh => (1, 0, 0) | .ldrh => (1, 0, 1) | .ldrshx => (1, 0, 2) | .ldrshw => (1, 0, 3)
  | .strw => (2, 0, 0) | .ldrw => (2, 0, 1) | .ldrsw => (2, 0, 2)
  | .strx => (3, 0, 0) | .ldrx => (3, 0, 1)
  | .strs => (2, 1, 0) | .ldrs => (2, 1, 1) | .strd => (3, 1, 0) | .ldrd => (3, 1, 1)

def Access.all : List Access :=
  [.strb, .ldrb, .ldrsbx, .ldrsbw, .strh, .ldrh, .ldrshx, .ldrshw, .strw, .ldrw, .ldrsw, .strx, .ldrx,
    .strs, .ldrs, .strd, .ldrd]

def Access.ofCode (size : BitVec 2) (v : BitVec 1) (opc : BitVec 2) : Option Access :=
  Access.all.find? fun a => a.code == (size, v, opc)

def Alu2.code : Alu2 → BitVec 6
  | .udiv => 2 | .sdiv => 3 | .lslv => 8 | .lsrv => 9 | .asrv => 10 | .rorv => 11
def Alu2.ofCode (v : BitVec 6) : Option Alu2 :=
  [Alu2.udiv, .sdiv, .lslv, .lsrv, .asrv, .rorv].find? fun a => a.code == v

/-- `REV` has a different code for each operand size. -/
def Alu1.code (sf : Bool) : Alu1 → BitVec 6
  | .rbit => 0 | .rev16 => 1 | .rev => if sf then 3 else 2 | .clz => 4 | .cls => 5
def Alu1.ofCode (sf : Bool) (v : BitVec 6) : Option Alu1 :=
  [Alu1.rbit, .rev16, .rev, .clz, .cls].find? fun a => a.code sf == v

/-- sf, op31 (23:21) and o0 (15). -/
def Mul.code : Mul → BitVec 1 × BitVec 2 × BitVec 1 × BitVec 1
  | .madd sf => (bit sf, 0, 0, 0) | .msub sf => (bit sf, 0, 0, 1)
  | .smulh => (1, 1, 0, 0) | .umulh => (1, 3, 0, 0)
def Mul.ofCode (sf : BitVec 1) (t : BitVec 2) (u o : BitVec 1) : Option Mul :=
  [Mul.madd false, .madd true, .msub false, .msub true, .smulh, .umulh].find? fun a => a.code == (sf, t, u, o)

/-- ftype (23:22) and opcode (20:15). -/
def Float1.code : Float1 → BitVec 2 × BitVec 6
  | .mov dbl => (0#1 ++ bit dbl, 0) | .abs dbl => (0#1 ++ bit dbl, 1) | .neg dbl => (0#1 ++ bit dbl, 2)
  | .sqrt dbl => (0#1 ++ bit dbl, 3) | .toSingle => (1, 4) | .toDouble => (0, 5)
def Float1.ofCode (t : BitVec 2) (o : BitVec 6) : Option Float1 :=
  [Float1.mov false, .mov true, .abs false, .abs true, .neg false, .neg true, .sqrt false, .sqrt true,
    .toSingle, .toDouble].find? fun a => a.code == (t, o)

def Float2.code : Float2 → BitVec 4
  | .mul => 0 | .div => 1 | .add => 2 | .sub => 3 | .max => 4 | .min => 5 | .nmul => 8
def Float2.ofCode (v : BitVec 4) : Option Float2 :=
  [Float2.mul, .div, .add, .sub, .max, .min, .nmul].find? fun a => a.code == v

@[simp] theorem flag_bit (b : Bool) : flag (bit b) = b := by cases b <;> rfl
@[simp] theorem bit_flag (v : BitVec 1) : bit (flag v) = v := by
  rcases BitVec.eq_zero_or_eq_one v with rfl | rfl <;> rfl
@[simp] theorem Logic.ofCode_code (a : Logic) : ofCode a.code = a := by cases a <;> rfl
@[simp] theorem Wide.ofCode_code (a : Wide) : ofCode a.code = some a := by cases a <;> rfl
@[simp] theorem Field.ofCode_code (a : Field) : ofCode a.code = some a := by cases a <;> rfl
@[simp] theorem Jump.ofCode_code (a : Jump) : ofCode a.code = some a := by cases a <;> rfl
@[simp] theorem Index.ofCode_code (a : Index) : ofCode a.code = some a := by cases a <;> rfl
@[simp] theorem Access.ofCode_code (a : Access) : ofCode a.code.1 a.code.2.1 a.code.2.2 = some a := by
  cases a <;> rfl
@[simp] theorem Alu2.ofCode_code (a : Alu2) : ofCode a.code = some a := by cases a <;> rfl
@[simp] theorem Alu1.ofCode_code (sf : Bool) (a : Alu1) : ofCode sf (a.code sf) = some a := by
  cases a <;> cases sf <;> rfl
@[simp] theorem Mul.ofCode_code (a : Mul) :
    ofCode a.code.1 a.code.2.1 a.code.2.2.1 a.code.2.2.2 = some a := by
  cases a <;> first | rfl | (cases ‹Bool› <;> rfl)
@[simp] theorem Float1.ofCode_code (a : Float1) : ofCode a.code.1 a.code.2 = some a := by
  cases a <;> first | rfl | (cases ‹Bool› <;> rfl)
@[simp] theorem Float2.ofCode_code (a : Float2) : ofCode a.code = some a := by cases a <;> rfl

/-! ## Immediates that span several fields -/

/-- Bits 23:5. -/
def join19 (f : Fields) : BitVec 19 := f.t ++ (f.u ++ (f.m ++ (f.s ++ f.n)))

def put19 (v : BitVec 19) (sf : BitVec 1) (op : BitVec 2) (cls d : BitVec 5) : Fields :=
  let (t, v) := parts 2 17 v
  let (u, v) := parts 1 16 v
  let (m, v) := parts 5 11 v
  let (s, n) := parts 6 5 v
  ⟨sf, op, cls, t, u, m, s, n, d⟩

@[simp] theorem join_put19 (v sf op cls d) : join19 (put19 v sf op cls d) = v := by
  simp only [join19, put19]
  repeat rw [append_parts]

/-- Bits 21:10. -/
def join12 (f : Fields) : BitVec 12 := f.u ++ (f.m ++ f.s)

def put12 (v : BitVec 12) (sf : BitVec 1) (op : BitVec 2) (cls : BitVec 5) (t : BitVec 2) (n d : BitVec 5) :
    Fields :=
  let (u, v) := parts 1 11 v
  let (m, s) := parts 5 6 v
  ⟨sf, op, cls, t, u, m, s, n, d⟩

@[simp] theorem join_put12 (v sf op cls t n d) : join12 (put12 v sf op cls t n d) = v := by
  simp only [join12, put12]
  repeat rw [append_parts]

/-- Bits 21:16. -/
def join6 (f : Fields) : BitVec 6 := f.u ++ f.m

def put6 (v : BitVec 6) (sf : BitVec 1) (op : BitVec 2) (cls : BitVec 5) (t : BitVec 2) (s : BitVec 6)
    (n d : BitVec 5) : Fields :=
  let (u, m) := parts 1 5 v
  ⟨sf, op, cls, t, u, m, s, n, d⟩

@[simp] theorem join_put6 (v sf op cls t s n d) : join6 (put6 v sf op cls t s n d) = v := by
  simp only [join6, put6]
  repeat rw [append_parts]

/-- Bits 20:5. -/
def join16 (f : Fields) : BitVec 16 := f.m ++ (f.s ++ f.n)

def put16 (v : BitVec 16) (sf : BitVec 1) (op : BitVec 2) (cls : BitVec 5) (t : BitVec 2) (u : BitVec 1)
    (d : BitVec 5) : Fields :=
  let (m, v) := parts 5 11 v
  let (s, n) := parts 6 5 v
  ⟨sf, op, cls, t, u, m, s, n, d⟩

@[simp] theorem join_put16 (v sf op cls t u d) : join16 (put16 v sf op cls t u d) = v := by
  simp only [join16, put16]
  repeat rw [append_parts]

/-- Bits 25:0. -/
def join26 (f : Fields) : BitVec 26 := (parts 3 2 f.cls).2 ++ (join19 f ++ f.d)

def put26 (v : BitVec 26) (sf : BitVec 1) : Fields :=
  let (c, v) := parts 2 24 v
  let (v, d) := parts 19 5 v
  put19 v sf 0 (5#3 ++ c) d

@[simp] theorem join_put26 (v sf) : join26 (put26 v sf) = v := by
  simp only [join26, put26, join_put19]
  simp only [put19, parts_append]
  repeat rw [append_parts]

/-! ## Encoding -/

def Inst.fields : Inst → Fields
  | .adr page imm d =>
    let (hi, lo) := parts 19 2 imm
    put19 hi (bit page) lo 0b10000 d
  | .addImm sf sub flags shift imm n d =>
    put12 imm (bit sf) (bit sub ++ bit flags) 0b10001 (0#1 ++ bit shift) n d
  | .logicImm sf op N immr imms n d => put6 immr (bit sf) op.code 0b10010 (0#1 ++ N) imms n d
  | .moveWide sf op hw imm d =>
    let (h, l) := parts 1 1 hw
    put16 imm (bit sf) op.code 0b10010 (1#1 ++ h) l d
  | .bitfield sf op N immr imms n d => put6 immr (bit sf) op.code 0b10011 (0#1 ++ N) imms n d
  | .branchCond cond imm => put19 imm 0 0b10 0b10100 (0#1 ++ cond)
  | .branch link imm => put26 imm (bit link)
  | .compareBranch sf nonzero imm t => put19 imm (bit sf) 0b01 (0b1010#4 ++ bit nonzero) t
  | .testBranch nonzero b imm t =>
    let (b5, b40) := parts 1 5 b
    put19 (b40 ++ imm) b5 0b01 (0b1011#4 ++ bit nonzero) t
  | .jump op n =>
    let (h, l) := parts 1 1 op.code
    ⟨1, 0b10, 0b10110, 0#1 ++ h, l, 0b11111, 0, n, 0⟩
  | .nop => ⟨1, 0b10, 0b10101, 0, 0, 0b00011, 0b001000, 0, 0b11111⟩
  | .pair idx load imm t2 n t =>
    let (h, l) := parts 1 1 (match idx with | .off => 0b10#2 | .post => 0b01#2 | .pre => 0b11#2)
    let (v, i) := parts 6 1 imm
    put6 v 1 0b01 (0b0100#4 ++ h) (l ++ bit load) (i ++ t2) n t
  | .memImm a imm n t =>
    let (z1, z0) := parts 1 1 a.code.1
    put12 imm z1 (z0 ++ 1#1) (0b11#2 ++ (a.code.2.1 ++ 0b01#2)) a.code.2.2 n t
  | .memIdx a idx imm n t =>
    let (z1, z0) := parts 1 1 a.code.1
    let (m, l) := parts 5 4 imm
    ⟨z1, z0 ++ 1#1, 0b11#2 ++ (a.code.2.1 ++ 0b00#2), a.code.2.2, 0, m, l ++ idx.code, n, t⟩
  | .memReg a m ext scaled n t =>
    let (z1, z0) := parts 1 1 a.code.1
    ⟨z1, z0 ++ 1#1, 0b11#2 ++ (a.code.2.1 ++ 0b00#2), a.code.2.2, 1, m, ext ++ (bit scaled ++ 0b10#2), n, t⟩
  | .logicReg sf op shift invert m amount n d =>
    ⟨bit sf, op.code, 0b01010, shift, bit invert, m, amount, n, d⟩
  | .addReg sf sub flags shift m amount n d =>
    ⟨bit sf, bit sub ++ bit flags, 0b01011, shift, 0, m, amount, n, d⟩
  | .addExt sf sub flags m ext amount n d =>
    ⟨bit sf, bit sub ++ bit flags, 0b01011, 0, 1, m, ext ++ amount, n, d⟩
  | .select sf inc m cond n d => ⟨bit sf, 0b00, 0b11010, 0b10, 0, m, cond ++ (0#1 ++ bit inc), n, d⟩
  | .alu2 sf op m n d => ⟨bit sf, 0b00, 0b11010, 0b11, 0, m, op.code, n, d⟩
  | .alu1 sf op n d => ⟨bit sf, 0b10, 0b11010, 0b11, 0, 0, op.code sf, n, d⟩
  | .mul op m a n d =>
    ⟨op.code.1, 0b00, 0b11011, op.code.2.1, op.code.2.2.1, m, op.code.2.2.2 ++ a, n, d⟩
  | .float1 op n d =>
    let (h, l) := parts 5 1 op.code.2
    ⟨0, 0b00, 0b11110, op.code.1, 1, h, l ++ 0b10000#5, n, d⟩
  | .float2 dbl op m n d => ⟨0, 0b00, 0b11110, 0#1 ++ bit dbl, 1, m, op.code ++ 0b10#2, n, d⟩
  | .float3 dbl negate sub m a n d =>
    ⟨0, 0b00, 0b11111, 0#1 ++ bit dbl, bit negate, m, bit sub ++ a, n, d⟩
  | .floatCmp dbl m n => ⟨0, 0b00, 0b11110, 0#1 ++ bit dbl, 1, m, 0b001000, n, 0⟩
  | .floatCmpZero dbl n => ⟨0, 0b00, 0b11110, 0#1 ++ bit dbl, 1, 0, 0b001000, n, 0b01000⟩
  | .floatImm dbl imm d =>
    let (h, l) := parts 5 3 imm
    ⟨0, 0b00, 0b11110, 0#1 ++ bit dbl, 1, h, l ++ 0b100#3, 0, d⟩
  | .floatSelect dbl m cond n d => ⟨0, 0b00, 0b11110, 0#1 ++ bit dbl, 1, m, cond ++ 0b11#2, n, d⟩
  | .floatOfInt sf dbl unsigned n d =>
    ⟨bit sf, 0b00, 0b11110, 0#1 ++ bit dbl, 1, 0b0001#4 ++ bit unsigned, 0, n, d⟩
  | .intOfFloat sf dbl unsigned n d =>
    ⟨bit sf, 0b00, 0b11110, 0#1 ++ bit dbl, 1, 0b1100#4 ++ bit unsigned, 0, n, d⟩
  | .floatOfBits dbl n d => ⟨bit dbl, 0b00, 0b11110, 0#1 ++ bit dbl, 1, 0b00111, 0, n, d⟩
  | .bitsOfFloat dbl n d => ⟨bit dbl, 0b00, 0b11110, 0#1 ++ bit dbl, 1, 0b00110, 0, n, d⟩

def Inst.encode (i : Inst) : Word := i.fields.pack

/-! ## Decoding -/

/-- Take a value when the fixed bits are as required. -/
def guarded {A : Type} (c : Bool) (a : Option A) : Option A := if c then a else none

def decodeImmediate (f : Fields) : Option Inst :=
  let (hi, lo) := parts 1 1 f.t
  let (o1, o0) := parts 1 1 f.op
  if f.cls == 0b10000 then some (.adr (flag f.sf) (join19 f ++ f.op) f.d)
  else if f.cls == 0b10001 then
    guarded (hi == 0) (some (.addImm (flag f.sf) (flag o1) (flag o0) (flag lo) (join12 f) f.n f.d))
  else if f.cls == 0b10010 then
    if hi == 0 then some (.logicImm (flag f.sf) (.ofCode f.op) lo (join6 f) f.s f.n f.d)
    else (Wide.ofCode f.op).map fun op => .moveWide (flag f.sf) op (lo ++ f.u) (join16 f) f.d
  else guarded (hi == 0)
    ((Field.ofCode f.op).map fun op => .bitfield (flag f.sf) op lo (join6 f) f.s f.n f.d)

def decodeBranch (f : Fields) : Option Inst :=
  let (k, x) := parts 4 1 f.cls
  if f.op == 0b00 then some (.branch (flag f.sf) (join26 f))
  else if f.op == 0b01 then
    if k == 0b1010 then some (.compareBranch (flag f.sf) (flag x) (join19 f) f.d)
    else
      let (b40, imm) := parts 5 14 (join19 f)
      some (.testBranch (flag x) (f.sf ++ b40) imm f.d)
  else if f.op == 0b10 then
    if f.cls == 0b10100 then
      let (z, cond) := parts 1 4 f.d
      guarded (f.sf == 0 && z == 0) (some (.branchCond cond (join19 f)))
    else if f.cls == 0b10110 then
      let (z, h) := parts 1 1 f.t
      guarded (f.sf == 1 && z == 0 && f.m == 0b11111 && f.s == 0 && f.d == 0)
        ((Jump.ofCode (h ++ f.u)).map fun op => .jump op f.n)
    else guarded (f == Inst.nop.fields) (some .nop)
  else none

def decodePair (f : Fields) : Option Inst :=
  let (_, h) := parts 4 1 f.cls
  let (l, load) := parts 1 1 f.t
  let (i, t2) := parts 1 5 f.s
  guarded (f.sf == 1 && f.op == 0b01) <|
    (if h ++ l == 0b10#2 then some Index.off else if h ++ l == 0b01#2 then some .post
      else if h ++ l == 0b11#2 then some .pre else none).map fun idx =>
        .pair idx (flag load) (join6 f ++ i) t2 f.n f.d

def decodeMemory (f : Fields) : Option Inst :=
  let (_, c) := parts 2 3 f.cls
  let (v, k) := parts 1 2 c
  let (z0, o) := parts 1 1 f.op
  guarded (o == 1) <| (Access.ofCode (f.sf ++ z0) v f.t).bind fun a =>
    if k == 0b01 then some (.memImm a (join12 f) f.n f.d)
    else if f.u == 0 then
      let (l, i) := parts 4 2 f.s
      (Index.ofCode i).map fun idx => .memIdx a idx (f.m ++ l) f.n f.d
    else
      let (ext, r) := parts 3 3 f.s
      let (scaled, r) := parts 1 2 r
      guarded (r == 0b10) (some (.memReg a f.m ext (flag scaled) f.n f.d))

def decodeRegister (f : Fields) : Option Inst :=
  let (o1, o0) := parts 1 1 f.op
  if f.cls == 0b01010 then
    some (.logicReg (flag f.sf) (.ofCode f.op) f.t (flag f.u) f.m f.s f.n f.d)
  else if f.cls == 0b01011 then
    if f.u == 0 then some (.addReg (flag f.sf) (flag o1) (flag o0) f.t f.m f.s f.n f.d)
    else
      let (ext, amount) := parts 3 3 f.s
      guarded (f.t == 0) (some (.addExt (flag f.sf) (flag o1) (flag o0) f.m ext amount f.n f.d))
  else if f.cls == 0b11010 then
    guarded (f.u == 0) <|
      if f.op == 0b00 then
        if f.t == 0b10 then
          let (cond, r) := parts 4 2 f.s
          let (z, inc) := parts 1 1 r
          guarded (z == 0) (some (.select (flag f.sf) (flag inc) f.m cond f.n f.d))
        else guarded (f.t == 0b11) ((Alu2.ofCode f.s).map fun op => .alu2 (flag f.sf) op f.m f.n f.d)
      else guarded (f.op == 0b10 && f.t == 0b11 && f.m == 0)
        ((Alu1.ofCode (flag f.sf) f.s).map fun op => .alu1 (flag f.sf) op f.n f.d)
  else
    let (o, a) := parts 1 5 f.s
    guarded (f.op == 0b00) ((Mul.ofCode f.sf f.t f.u o).map fun op => .mul op f.m a f.n f.d)

/-- Instructions with 000 in the low four bits of `s`. -/
def decodeConversion (f : Fields) (dbl : Bool) : Option Inst :=
  let (k, unsigned) := parts 4 1 f.m
  if k == 0b0001 then some (.floatOfInt (flag f.sf) dbl (flag unsigned) f.n f.d)
  else if k == 0b1100 then some (.intOfFloat (flag f.sf) dbl (flag unsigned) f.n f.d)
  else guarded (k == 0b0011 && flag f.sf == dbl)
    (some (if flag unsigned then .floatOfBits dbl f.n f.d else .bitsOfFloat dbl f.n f.d))

def decodeFloat (f : Fields) : Option Inst :=
  let (z, t) := parts 1 1 f.t
  let dbl := flag t
  guarded (f.op == 0b00 && z == 0) <|
  if f.cls == 0b11111 then
    let (o, a) := parts 1 5 f.s
    guarded (f.sf == 0) (some (.float3 dbl (flag f.u) (flag o) f.m a f.n f.d))
  else guarded (f.u == 1) <|
    if f.s == 0 then decodeConversion f dbl
    else guarded (f.sf == 0) <|
    let (h, l) := parts 4 2 f.s
    if l == 0b10 then (Float2.ofCode h).map fun op => .float2 dbl op f.m f.n f.d
    else if l == 0b11 then some (.floatSelect dbl f.m h f.n f.d)
    else if f.s == 0b001000 then
      if f.d == 0 then some (.floatCmp dbl f.m f.n)
      else guarded (f.d == 0b01000 && f.m == 0) (some (.floatCmpZero dbl f.n))
    else
      let (x, r) := parts 3 3 f.s
      if r == 0b100 then guarded (f.n == 0) (some (.floatImm dbl (f.m ++ x) f.d))
      else
        let (y, r) := parts 1 5 f.s
        guarded (r == 0b10000) ((Float1.ofCode f.t (f.m ++ y)).map fun op => .float1 op f.n f.d)

def decodeFields (f : Fields) : Option Inst :=
  let (g, _) := parts 3 2 f.cls
  if g == 0b100 then decodeImmediate f
  else if g == 0b101 then decodeBranch f
  else if g == 0b010 then
    let (k, _) := parts 4 1 f.cls
    if k == 0b0100 then decodePair f else decodeRegister f
  else if f.cls == 0b11010 || f.cls == 0b11011 then decodeRegister f
  else if f.cls == 0b11110 || f.cls == 0b11111 then decodeFloat f
  else if g == 0b110 || g == 0b111 then decodeMemory f
  else none

def decode (w : Word) : Option Inst := decodeFields (unpack w)

end LCC.AArch64.Machine
