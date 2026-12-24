/- A32 instruction words: the instructions that the compiler emits, their
   encoding, and a decoder.

   Field names and values follow the A32 chapters of the Arm Architecture
   Reference Manual (F4, F5, F6). A single-precision register of the compiler
   is the low half of a D register; only moves between registers name the
   others. The decoder knows only the instructions below. -/

namespace LCC.ARM.A32

abbrev Reg := BitVec 4
abbrev Word := BitVec 32

/-! ## Splitting and joining bit fields -/

def parts (a b : Nat) (v : BitVec (a + b)) : BitVec a × BitVec b :=
  (v.extractLsb' b a, v.extractLsb' 0 b)

@[simp] theorem parts_append {a b : Nat} (x : BitVec a) (y : BitVec b) : parts a b (x ++ y) = (x, y) := by
  simp [parts, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

@[simp] theorem append_parts (a b : Nat) (v : BitVec (a + b)) : (parts a b v).1 ++ (parts a b v).2 = v :=
  BitVec.extractLsb'_append_extractLsb'

/-- An instruction word cut at boundaries that suit all classes. -/
structure Fields where
  cond : BitVec 4     -- 31:28
  cls : BitVec 3      -- 27:25
  op : BitVec 4       -- 24:21
  l : BitVec 1        -- 20
  n : BitVec 4        -- 19:16
  d : BitVec 4        -- 15:12
  s : BitVec 4        -- 11:8
  x : BitVec 1        -- 7
  ty : BitVec 2       -- 6:5
  r : BitVec 1        -- 4
  m : BitVec 4        -- 3:0
  deriving DecidableEq, Repr

def Fields.pack (f : Fields) : Word :=
  f.cond ++ (f.cls ++ (f.op ++ (f.l ++ (f.n ++ (f.d ++ (f.s ++ (f.x ++ (f.ty ++ (f.r ++ f.m)))))))))

def unpack (w : Word) : Fields :=
  let (cond, w) := parts 4 28 w
  let (cls, w) := parts 3 25 w
  let (op, w) := parts 4 21 w
  let (l, w) := parts 1 20 w
  let (n, w) := parts 4 16 w
  let (d, w) := parts 4 12 w
  let (s, w) := parts 4 8 w
  let (x, w) := parts 1 7 w
  let (ty, w) := parts 2 5 w
  let (r, m) := parts 1 4 w
  ⟨cond, cls, op, l, n, d, s, x, ty, r, m⟩

theorem unpack_pack (f : Fields) : unpack f.pack = f := by
  simp only [unpack, Fields.pack, parts_append]

/-! ## Instructions -/

inductive Alu where
  | and | eor | sub | rsb | add | adc | sbc | rsc | orr | mov | bic | mvn
  deriving DecidableEq, Repr

inductive Mul where
  | mul | mla | umull | smull
  deriving DecidableEq, Repr

inductive Unary where
  | clz | rev | rev16
  deriving DecidableEq, Repr

/-- The second operand of data-processing instructions. -/
inductive Operand where
  | imm (rot : BitVec 4) (val : BitVec 8)
  | shift (m : Reg) (type : BitVec 2) (amount : BitVec 5)
  | shiftReg (m : Reg) (type : BitVec 2) (s : Reg)
  deriving DecidableEq, Repr

/-- The offset of word and byte accesses. -/
inductive Offset where
  | imm (val : BitVec 12)
  | shift (m : Reg) (type : BitVec 2) (amount : BitVec 5)
  deriving DecidableEq, Repr

/-- The offset of the other integer accesses. -/
inductive Offset8 where
  | imm (val : BitVec 8)
  | reg (m : Reg)
  deriving DecidableEq, Repr

inductive Half where
  | strh | ldrh | ldrsb | ldrsh
  deriving DecidableEq, Repr

/-- How an access updates its base register. -/
inductive Index where
  | off | post | pre
  deriving DecidableEq, Repr

inductive Fp2 where
  | add | sub | mul | div
  deriving DecidableEq, Repr

/-- `cvt` converts to the other format. The last four convert from and to
    32-bit integers, signed or not. -/
inductive Fp1 where
  | abs | neg | sqrt | cmp | cvt | ofInt | ofIntu | toInt | toIntu
  deriving DecidableEq, Repr

/-- `dbl` selects double precision. In conversions it is the format of the
    floating-point side, and for `cvt` of the source. -/
inductive Inst where
  | alu (op : Alu) (s : Bool) (n d : Reg) (o : Operand)
  | cmp (neg : Bool) (n : Reg) (o : Operand)
  | wide (top : Bool) (imm : BitVec 16) (d : Reg)
  | mul (op : Mul) (h l s m : Reg)
  | div (signed : Bool) (d n m : Reg)
  | unary (op : Unary) (d m : Reg)
  | sbfx (d n : Reg) (lsb widthm1 : BitVec 5)
  | mem (load byte up : Bool) (idx : Index) (n t : Reg) (o : Offset)
  | half (op : Half) (up : Bool) (idx : Index) (n t : Reg) (o : Offset8)
  | branch (link : Bool) (imm : BitVec 24)
  | jump (link : Bool) (m : Reg)
  | fp2 (op : Fp2) (dbl : Bool) (n d m : Reg)
  | fp1 (op : Fp1) (dbl : Bool) (d m : Reg)
  | fcmpz (dbl : Bool) (d : Reg)
  | fmovd (d m : Reg)
  | fmovs (d m : BitVec 5)
  | core (toCore : Bool) (f : BitVec 5) (t : Reg)
  | core2 (toCore : Bool) (t t2 : Reg) (m : Reg)
  | fmem (load dbl up : Bool) (imm : BitVec 8) (n d : Reg)
  | fflags
  deriving DecidableEq, Repr

/-! ## Codes -/

def Alu.code : Alu → BitVec 4
  | .and => 0 | .eor => 1 | .sub => 2 | .rsb => 3 | .add => 4 | .adc => 5 | .sbc => 6 | .rsc => 7
  | .orr => 12 | .mov => 13 | .bic => 14 | .mvn => 15

def Alu.all : List Alu := [.and,.eor,.sub,.rsb,.add,.adc,.sbc,.rsc,.orr,.mov,.bic,.mvn]
def Alu.ofCode (v : BitVec 4) : Option Alu := Alu.all.find? (·.code = v)

def Mul.code : Mul → BitVec 4
  | .mul => 0 | .mla => 1 | .umull => 4 | .smull => 6

def Mul.ofCode (v : BitVec 4) : Option Mul := [Mul.mul,.mla,.umull,.smull].find? (·.code = v)

/-- The bits L and 6:5. -/
def Half.code : Half → BitVec 1 × BitVec 2
  | .strh => (0,1) | .ldrh => (1,1) | .ldrsb => (1,2) | .ldrsh => (1,3)

def Half.ofCode (v : BitVec 1 × BitVec 2) : Option Half :=
  [Half.strh,.ldrh,.ldrsb,.ldrsh].find? (·.code = v)

/-- The bits P and W. -/
def Index.code : Index → BitVec 1 × BitVec 1
  | .off => (1,0) | .post => (0,0) | .pre => (1,1)

def Index.ofCode (v : BitVec 1 × BitVec 1) : Option Index :=
  [Index.off,.post,.pre].find? (·.code = v)

/-- The bits 24:20 and 6. -/
def Fp2.code : Fp2 → BitVec 4 × BitVec 1 × BitVec 2
  | .add => (1,1,0) | .sub => (1,1,2) | .mul => (1,0,0) | .div => (4,0,0)

def Fp2.ofCode (v : BitVec 4 × BitVec 1 × BitVec 2) : Option Fp2 :=
  [Fp2.add,.sub,.mul,.div].find? (·.code = v)

/-- The bits 19:16 and 7. -/
def Fp1.code : Fp1 → BitVec 4 × BitVec 1
  | .abs => (0,1) | .neg => (1,0) | .sqrt => (1,1) | .cmp => (4,0) | .cvt => (7,1)
  | .ofInt => (8,1) | .ofIntu => (8,0) | .toInt => (13,1) | .toIntu => (12,1)

def Fp1.ofCode (v : BitVec 4 × BitVec 1) : Option Fp1 :=
  [Fp1.abs,.neg,.sqrt,.cmp,.cvt,.ofInt,.ofIntu,.toInt,.toIntu].find? (·.code = v)

def bit (b : Bool) : BitVec 1 := BitVec.ofBool b
def flag (v : BitVec 1) : Bool := v == 1
@[simp] theorem flag_bit (b : Bool) : flag (bit b) = b := by cases b <;> rfl

/-- `101` and the bit for double precision. -/
def size (dbl : Bool) : BitVec 4 := if dbl then 11 else 10
def isDouble (s : BitVec 4) : Bool := s == 11
@[simp] theorem isDouble_size (b : Bool) : isDouble (size b) = b := by cases b <;> rfl

/-! ## Encoding -/

/-- The low eight bits of a word. -/
def Fields.put8 (f : Fields) (v : BitVec 8) : Fields :=
  let (x, v) := parts 1 7 v
  let (ty, v) := parts 2 5 v
  let (r, m) := parts 1 4 v
  { f with x, ty, r, m }

def Fields.low8 (f : Fields) : BitVec 8 := f.x ++ (f.ty ++ (f.r ++ f.m))

def Fields.put5 (f : Fields) (v : BitVec 5) : Fields :=
  { f with s := (parts 4 1 v).1, x := (parts 4 1 v).2 }

def Fields.amount (f : Fields) : BitVec 5 := f.s ++ f.x

def Fields.operand (f : Fields) : Operand → Fields
  | .imm rot val => { f with cls := 1, s := rot }.put8 val
  | .shift m ty amount => { f with cls := 0, ty, r := 0, m }.put5 amount
  | .shiftReg m ty s => { f with cls := 0, s, x := 0, ty, r := 1, m }

def Fields.offset (f : Fields) : Offset → Fields
  | .imm val => { f with cls := 2, s := (parts 4 8 val).1 }.put8 (parts 4 8 val).2
  | .shift m ty amount => { f with cls := 3, ty, r := 0, m }.put5 amount

/-- A word of zeros under a condition. -/
def blank (c : BitVec 4) : Fields := ⟨c, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def bits4 (a b c d : BitVec 1) : BitVec 4 := a ++ (b ++ (c ++ d))

def Inst.fields (c : BitVec 4) : Inst → Fields
  | .alu op s n d o => { blank c with op := op.code, l := bit s, n, d }.operand o
  | .cmp neg n o => { blank c with op := if neg then 11 else 10, l := 1, n }.operand o
  | .wide top imm d =>
    let (n, v) := parts 4 12 imm
    let (s, v) := parts 4 8 v
    { blank c with cls := 1, op := if top then 10 else 8, n, d, s }.put8 v
  | .mul op h l s m => { blank c with op := op.code, n := h, d := l, s, x := 1, r := 1, m }
  | .div signed d n m =>
    { blank c with cls := 3, op := if signed then 8 else 9, l := 1, n := d, d := 15, s := m, r := 1, m := n }
  | .unary .clz d m => { blank c with op := 11, n := 15, d, s := 15, r := 1, m }
  | .unary .rev d m => { blank c with cls := 3, op := 5, l := 1, n := 15, d, s := 15, ty := 1, r := 1, m }
  | .unary .rev16 d m => { blank c with cls := 3, op := 5, l := 1, n := 15, d, s := 15, x := 1, ty := 1, r := 1, m }
  | .sbfx d n lsb width =>
    { blank c with cls := 3, op := 13, l := (parts 1 4 width).1, n := (parts 1 4 width).2, d, ty := 2, r := 1, m := n }.put5 lsb
  | .mem load byte up idx n t o =>
    { blank c with op := bits4 idx.code.1 (bit up) (bit byte) idx.code.2, l := bit load, n, d := t }.offset o
  | .half op up idx n t o =>
    let f := { blank c with l := op.code.1, n, d := t, x := 1, ty := op.code.2, r := 1 }
    match o with
    | .imm v => { f with op := bits4 idx.code.1 (bit up) 1 idx.code.2, s := (parts 4 4 v).1, m := (parts 4 4 v).2 }
    | .reg m => { f with op := bits4 idx.code.1 (bit up) 0 idx.code.2, m }
  | .branch link imm =>
    let (op, v) := parts 3 21 imm
    let (l, v) := parts 1 20 v
    let (n, v) := parts 4 16 v
    let (d, v) := parts 4 12 v
    let (s, v) := parts 4 8 v
    { blank c with cls := 5, op := bit link ++ op, l, n, d, s }.put8 v
  | .jump link m => { blank c with op := 9, n := 15, d := 15, s := 15, ty := if link then 1 else 0, r := 1, m }
  | .fp2 op dbl n d m => { blank c with cls := 7, op := op.code.1, l := op.code.2.1, n, d, s := size dbl, ty := op.code.2.2, m }
  | .fp1 op dbl d m => { blank c with cls := 7, op := 5, l := 1, n := op.code.1, d, s := size dbl, x := op.code.2, ty := 2, m }
  | .fcmpz dbl d => { blank c with cls := 7, op := 5, l := 1, n := 5, d, s := size dbl, ty := 2 }
  | .fmovd d m => { blank c with cls := 7, op := 5, l := 1, d, s := size true, ty := 2, m }
  | .fmovs d m =>
    { blank c with cls := 7, op := bits4 0 1 (parts 4 1 d).2 1, l := 1, d := (parts 4 1 d).1, s := size false
                   ty := (1 : BitVec 1) ++ (parts 4 1 m).2, m := (parts 4 1 m).1 }
  | .core toCore f t => { blank c with cls := 7, l := bit toCore, n := (parts 4 1 f).1, d := t, s := size false, x := (parts 4 1 f).2, r := 1 }
  | .core2 toCore t t2 m => { blank c with cls := 6, op := 2, l := bit toCore, n := t2, d := t, s := size true, r := 1, m }
  | .fmem load dbl up imm n d => { blank c with cls := 6, op := bits4 1 (bit up) 0 0, l := bit load, n, d, s := size dbl }.put8 imm
  | .fflags => { blank c with cls := 7, op := 7, l := 1, n := 1, d := 15, s := size false, r := 1 }

def Inst.encode (c : BitVec 4) (i : Inst) : Word := (i.fields c).pack

/-! ## Decoding -/

def Fields.getOperand (f : Fields) : Operand :=
  if f.cls = 1 then .imm f.s f.low8
  else if f.r = 0 then .shift f.m f.ty f.amount
  else .shiftReg f.m f.ty f.s

/-- The bits of `op`. -/
def cut4 (v : BitVec 4) : BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 :=
  let (a, v) := parts 1 3 v
  let (b, v) := parts 1 2 v
  let (c, d) := parts 1 1 v
  (a, b, c, d)

@[simp] theorem cut4_bits (a b c d : BitVec 1) : cut4 (bits4 a b c d) = (a, b, c, d) := by
  simp only [cut4, bits4, parts_append]

def Fields.guessAlu (f : Fields) : Option Inst :=
  if f.l = 1 ∧ f.op = 10 then some (.cmp false f.n f.getOperand)
  else if f.l = 1 ∧ f.op = 11 then some (.cmp true f.n f.getOperand)
  else (Alu.ofCode f.op).map (.alu · (flag f.l) f.n f.d f.getOperand)

def Fields.guessMem (f : Fields) (o : Offset) : Option Inst :=
  let (p, u, b, w) := cut4 f.op
  (Index.ofCode (p, w)).map (.mem (flag f.l) (flag b) (flag u) · f.n f.d o)

def Fields.guessHalf (f : Fields) : Option Inst :=
  let (p, u, i, w) := cut4 f.op
  match Index.ofCode (p, w), Half.ofCode (f.l, f.ty) with
  | some idx, some op => some (.half op (flag u) idx f.n f.d (if i = 1 then .imm (f.s ++ f.m) else .reg f.m))
  | _, _ => none

def Fields.guessData (f : Fields) : Option Inst :=
  if f.r = 1 ∧ f.x = 1 then
    if f.ty = 0 then (Mul.ofCode f.op).map (.mul · f.n f.d f.s f.m) else f.guessHalf
  else if f.op = 9 ∧ f.l = 0 then some (.jump (f.ty == 1) f.m)
  else if f.op = 11 ∧ f.l = 0 then some (.unary .clz f.d f.m)
  else f.guessAlu

def Fields.guessMedia (f : Fields) : Option Inst :=
  if f.r = 0 then f.guessMem (.shift f.m f.ty f.amount)
  else if f.ty = 0 then some (.div (f.op == 8) f.n f.m f.s)
  else if f.ty = 1 then some (.unary (if f.x = 1 then .rev16 else .rev) f.d f.m)
  else some (.sbfx f.d f.m f.amount (f.l ++ f.n))

def Fields.guessFloat (f : Fields) : Option Inst :=
  if f.r = 1 then
    if f.op = 7 then some .fflags else some (.core (flag f.l) (f.n ++ f.x) f.d)
  else if (cut4 f.op).2.1 = 1 ∧ (cut4 f.op).2.2.2 = 1 then
    if f.n = 5 then some (.fcmpz (isDouble f.s) f.d)
    else if f.n = 0 ∧ f.x = 0 then
      if isDouble f.s then some (.fmovd f.d f.m)
      else some (.fmovs (f.d ++ (cut4 f.op).2.2.1) (f.m ++ (parts 1 1 f.ty).2))
    else (Fp1.ofCode (f.n, f.x)).map (.fp1 · (isDouble f.s) f.d f.m)
  else (Fp2.ofCode (f.op, f.l, f.ty)).map (.fp2 · (isDouble f.s) f.n f.d f.m)

/-- The instruction that a word can be, if it is one of the above. -/
def Fields.guess (f : Fields) : Option Inst :=
  if f.cls = 0 then f.guessData
  else if f.cls = 1 then
    if f.l = 0 ∧ (f.op = 8 ∨ f.op = 10) then some (.wide (f.op == 10) (f.n ++ (f.s ++ f.low8)) f.d) else f.guessAlu
  else if f.cls = 2 then f.guessMem (.imm (f.s ++ f.low8))
  else if f.cls = 3 then f.guessMedia
  else if f.cls = 5 then
    some (.branch (flag (parts 1 3 f.op).1) ((parts 1 3 f.op).2 ++ (f.l ++ (f.n ++ (f.d ++ (f.s ++ f.low8))))))
  else if f.cls = 6 then
    if f.op = 2 then some (.core2 (flag f.l) f.d f.n f.m)
    else some (.fmem (flag f.l) (isDouble f.s) (flag (cut4 f.op).2.1) f.low8 f.n f.d)
  else if f.cls = 7 then f.guessFloat
  else none

/-- The condition and the instruction of a word. Condition 15 is for
    instructions that are not used here. -/
def decode (w : Word) : Option (BitVec 4 × Inst) :=
  let f := unpack w
  if f.cond = 15 then none
  else (f.guess.filter fun i => i.encode f.cond == w).map (f.cond, ·)

/-- The decoder accepts no other words. -/
theorem encode_decode {w : Word} {c : BitVec 4} {i : Inst} (h : decode w = some (c, i)) : i.encode c = w := by
  simp only [decode] at h
  split at h
  · contradiction
  obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact eq_of_beq (Option.filter_eq_some_iff.mp hj).2

/-! ## The decoder inverts the encoder -/

@[simp] theorem low8_put8 (f : Fields) (v : BitVec 8) : (f.put8 v).low8 = v := by
  simp only [Fields.low8, Fields.put8, append_parts]
@[simp] theorem amount_put5 (f : Fields) (v : BitVec 5) : (f.put5 v).amount = v := by
  simp only [Fields.amount, Fields.put5, append_parts]

section
variable (f : Fields) (v : BitVec 8) (u : BitVec 5)
@[simp] theorem put8_cond : (f.put8 v).cond = f.cond := rfl
@[simp] theorem put8_cls : (f.put8 v).cls = f.cls := rfl
@[simp] theorem put8_op : (f.put8 v).op = f.op := rfl
@[simp] theorem put8_l : (f.put8 v).l = f.l := rfl
@[simp] theorem put8_n : (f.put8 v).n = f.n := rfl
@[simp] theorem put8_d : (f.put8 v).d = f.d := rfl
@[simp] theorem put8_s : (f.put8 v).s = f.s := rfl
@[simp] theorem put5_cond : (f.put5 u).cond = f.cond := rfl
@[simp] theorem put5_cls : (f.put5 u).cls = f.cls := rfl
@[simp] theorem put5_op : (f.put5 u).op = f.op := rfl
@[simp] theorem put5_l : (f.put5 u).l = f.l := rfl
@[simp] theorem put5_n : (f.put5 u).n = f.n := rfl
@[simp] theorem put5_d : (f.put5 u).d = f.d := rfl
@[simp] theorem put5_ty : (f.put5 u).ty = f.ty := rfl
@[simp] theorem put5_r : (f.put5 u).r = f.r := rfl
@[simp] theorem put5_m : (f.put5 u).m = f.m := rfl
end

theorem fields_cond (c : BitVec 4) (i : Inst) : (i.fields c).cond = c := by
  cases i <;> first | rfl | skip
  case alu o => cases o <;> rfl
  case cmp o => cases o <;> rfl
  case unary op _ _ => cases op <;> rfl
  case mem o => cases o <;> rfl
  case half o => cases o <;> rfl

@[simp] theorem Alu.of_code (op : Alu) : Alu.ofCode op.code = some op := by cases op <;> rfl
@[simp] theorem Mul.of_code (op : Mul) : Mul.ofCode op.code = some op := by cases op <;> rfl
@[simp] theorem Half.of_code (op : Half) : Half.ofCode (op.code.1, op.code.2) = some op := by cases op <;> rfl
@[simp] theorem Index.of_code (op : Index) : Index.ofCode (op.code.1, op.code.2) = some op := by cases op <;> rfl
@[simp] theorem Fp2.of_code (op : Fp2) : Fp2.ofCode (op.code.1, op.code.2.1, op.code.2.2) = some op := by cases op <;> rfl
@[simp] theorem Fp1.of_code (op : Fp1) : Fp1.ofCode (op.code.1, op.code.2) = some op := by cases op <;> rfl

theorem get_operand (f : Fields) (o : Operand) : (f.operand o).getOperand = o := by
  cases o <;> simp [Fields.operand, Fields.getOperand] <;> rfl

/-- The fields of an operand do not suggest another class. -/
theorem operand_free (f : Fields) (o : Operand) :
    (f.operand o).op = f.op ∧ (f.operand o).l = f.l ∧ (f.operand o).n = f.n ∧ (f.operand o).d = f.d ∧
      ((f.operand o).cls = 0 ∧ ¬ ((f.operand o).r = 1 ∧ (f.operand o).x = 1) ∨ (f.operand o).cls = 1) := by
  cases o <;> simp [Fields.operand]

theorem guess_alu (f : Fields) (o : Operand) (h : f.l = 0 → f.op ≠ 8 ∧ f.op ≠ 9 ∧ f.op ≠ 10 ∧ f.op ≠ 11) :
    (f.operand o).guess = (f.operand o).guessAlu := by
  obtain ⟨op, l, -, -, ⟨cls, no⟩ | cls⟩ := operand_free f o
  · simp only [Fields.guess, cls, if_true, Fields.guessData, no, if_false, op, l]
    rw [if_neg (fun e => (h e.2).2.1 e.1), if_neg (fun e => (h e.2).2.2.2 e.1)]
  · rw [Fields.guess, cls, op, l, if_neg (by decide), if_pos rfl, if_neg fun e => e.2.elim (h e.1).1 (h e.1).2.2.1]

/-- Name the two parts of an immediate. -/
theorem cut (a b : Nat) (v : BitVec (a + b)) : ∃ (x : BitVec a) (y : BitVec b), v = x ++ y :=
  ⟨_, _, (append_parts a b v).symm⟩

theorem Alu.code_ne (op : Alu) : op.code ≠ 8 ∧ op.code ≠ 9 ∧ op.code ≠ 10 ∧ op.code ≠ 11 := by cases op <;> decide
theorem Fp2.code_ne (op : Fp2) : ¬ ((cut4 op.code.1).2.1 = 1 ∧ (cut4 op.code.1).2.2.2 = 1) := by cases op <;> decide
theorem Fp1.code_ne (op : Fp1) : op.code.1 ≠ 5 ∧ ¬ (op.code.1 = 0 ∧ op.code.2 = 0) := by cases op <;> decide

theorem one_op : (cut4 5#4).2.1 = 1#1 ∧ (cut4 5#4).2.2.2 = 1#1 := by decide

/-- Every instruction is recovered from its fields. -/
theorem guess_fields (c : BitVec 4) (i : Inst) : (i.fields c).guess = some i := by
  cases i with
  | alu op s n d o =>
    obtain ⟨a, b, a', b'⟩ := op.code_ne
    simp only [Inst.fields]
    rw [guess_alu _ _ (fun _ => op.code_ne)]
    obtain ⟨e₁, e₂, e₃, e₄, -⟩ := operand_free { blank c with op := op.code, l := bit s, n, d } o
    simp only [Fields.guessAlu, e₁, e₂, e₃, e₄, get_operand, flag_bit, Alu.of_code, Option.map_some, a', b', and_false, if_false]
  | cmp neg n o =>
    simp only [Inst.fields]
    rw [guess_alu _ _ (fun e => nomatch (show (1 : BitVec 1) = 0 from e))]
    obtain ⟨e₁, e₂, e₃, e₄, -⟩ := operand_free { blank c with op := if neg then 11 else 10, l := 1, n } o
    simp only [Fields.guessAlu, e₁, e₂, e₃, e₄, get_operand]
    cases neg <;> rfl
  | wide top imm d =>
    obtain ⟨n, v, rfl⟩ := cut 4 12 imm
    obtain ⟨s, v, rfl⟩ := cut 4 8 v
    simp only [Inst.fields, parts_append]
    cases top <;> simp [Inst.fields, Fields.guess, blank]
  | mul op h l s m => simp [Inst.fields, Fields.guess, Fields.guessData, blank]
  | div signed d n m => cases signed <;> rfl
  | unary op d m => cases op <;> rfl
  | sbfx d n lsb width =>
    obtain ⟨n, v, rfl⟩ := cut 1 4 width
    simp only [Inst.fields, parts_append]
    simp [Fields.guess, Fields.guessMedia, blank]
  | mem load byte up idx n t o =>
    cases o with
    | imm v =>
      obtain ⟨s, v, rfl⟩ := cut 4 8 v
      simp only [Inst.fields, Fields.offset, parts_append]
      simp [Fields.guess, Fields.guessMem, blank]
    | shift => simp [Inst.fields, Fields.guess, Fields.guessMem, Fields.guessMedia, Fields.offset, blank]
  | half op up idx n t o =>
    have ty : op.code.2 ≠ 0#2 := by cases op <;> decide
    cases o with
    | imm v =>
      obtain ⟨s, v, rfl⟩ := cut 4 4 v
      simp only [Inst.fields, parts_append]
      simp [Inst.fields, Fields.guess, Fields.guessData, Fields.guessHalf, blank, ty]
    | reg => simp [Inst.fields, Fields.guess, Fields.guessData, Fields.guessHalf, blank, ty]
  | branch link imm =>
    obtain ⟨op, v, rfl⟩ := cut 3 21 imm
    obtain ⟨l, v, rfl⟩ := cut 1 20 v
    obtain ⟨n, v, rfl⟩ := cut 4 16 v
    obtain ⟨d, v, rfl⟩ := cut 4 12 v
    obtain ⟨s, v, rfl⟩ := cut 4 8 v
    have e := parts_append (bit link) op
    simp only [Inst.fields, Fields.guess, blank, parts_append, put8_cls, put8_op, put8_l, put8_n, put8_d, put8_s, low8_put8, e, flag_bit]
    rfl
  | jump link m => cases link <;> rfl
  | fp2 op dbl n d m =>
    have h := op.code_ne
    simp only [Inst.fields, Fields.guess, Fields.guessFloat, blank, h, if_false, Fp2.of_code, isDouble_size, Option.map_some]
    rfl
  | fp1 op dbl d m =>
    obtain ⟨a, b⟩ := op.code_ne
    simp only [Inst.fields, Fields.guess, Fields.guessFloat, blank, a, b, if_false, Fp1.of_code, isDouble_size, Option.map_some]
    rfl
  | fcmpz dbl d =>
    simp only [Inst.fields, Fields.guess, Fields.guessFloat, blank, one_op, isDouble_size]
    rfl
  | fmovd d m =>
    simp only [Inst.fields, Fields.guess, Fields.guessFloat, blank, one_op, isDouble_size]
    rfl
  | fmovs d m =>
    obtain ⟨d, x, rfl⟩ := cut 4 1 d
    obtain ⟨m, y, rfl⟩ := cut 4 1 m
    have e := parts_append (1 : BitVec 1) y
    simp only [Inst.fields, Fields.guess, Fields.guessFloat, blank, parts_append, cut4_bits, e]
    rfl
  | core toCore f t =>
    obtain ⟨d, x, rfl⟩ := cut 4 1 f
    simp only [Inst.fields, parts_append]
    simp [Fields.guess, Fields.guessFloat, blank]
  | core2 toCore t t2 m => simp [Inst.fields, Fields.guess, blank]
  | fmem load dbl up imm n d =>
    have : bits4 1#1 (bit up) 0#1 0#1 ≠ 2#4 := by cases up <;> decide
    simp [Inst.fields, Fields.guess, blank, this]
  | fflags => rfl

theorem decode_encode (i : Inst) {c : BitVec 4} (hc : c ≠ 15) : decode (i.encode c) = some (c, i) := by
  simp only [decode, Inst.encode, unpack_pack, fields_cond, guess_fields, if_neg hc, Option.filter_some, beq_self_eq_true,
    if_true, Option.map_some]

end LCC.ARM.A32
