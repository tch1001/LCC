/- Concrete AMD64 execution of the decoded instructions, with one flat
   memory shared by code and stack. Every register, flag and byte has a
   value. Instructions are fetched from the current memory at RIP on every
   step, so nothing here assumes that code is immutable. Where the
   architecture leaves a flag undefined, the caller supplies a value for
   that particular dynamic step. Paging, permissions, alignment checks,
   canonical addresses, interrupts and other cores are outside the model. -/
import LCC.X86.Binary.Calls.Decode
import LCC.X86.Binary.Loop.Integer

namespace LCC.Binary.Calls

abbrev Word := LCC.Int64
abbrev Flags := Machine.Flags

/-- Of the vector registers only the low 64 bits are present. No covered
    instruction moves the upper half into the lower one. -/
structure State where
  rip : Word
  regs : Reg → Word
  flags : Flags
  mem : Machine.Mem
  xmm : Reg → Word

/-- The stack pointer is register four. -/
abbrev rsp : Reg := 4

def set (regs : Reg → Word) (r : Reg) (v : Word) : Reg → Word :=
  fun t => if t = r then v else regs t

def low (v : Word) : LCC.Int32 := v.setWidth 32

/-- A 32-bit result clears the upper half of its destination. -/
def set32 (regs : Reg → Word) (r : Reg) (v : LCC.Int32) : Reg → Word :=
  set regs r (v.setWidth 64)

def write (m : Machine.Mem) (p : Nat) (xs : Bytes) : Machine.Mem :=
  fun a => if p ≤ a ∧ a < p + xs.length then xs[a-p]?.getD 0 else m a

/-- The value of n bytes. A cell is a byte, so only its remainder matters. -/
def read (m : Machine.Mem) (p n : Nat) : Nat := unsigned ((Machine.fetch m p n).map (· % 256))

def Address.eval (a : Address) (regs : Reg → Word) : Word :=
  (a.base.map regs).getD 0 +
    ((a.index.map fun x => regs x.1 * BitVec.ofNat 64 x.2).getD 0 + BitVec.ofInt 64 a.disp)

/-- The 67 prefix computes an address modulo 2^32. -/
def Address.eval32 (a : Address) (regs : Reg → Word) : LCC.Int32 :=
  (a.base.map fun r => low (regs r)).getD 0 +
    ((a.index.map fun x => low (regs x.1) * BitVec.ofNat 32 x.2).getD 0 + BitVec.ofInt 32 a.disp)

def Size.bytes : Size → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8

/-- The register contents after a load, from the value read. -/
def Size.extend (n : Size) (sign : Bool) (x : Nat) : Word :=
  let part (w : Nat) := (if sign then (BitVec.ofNat w x).signExtend 32 else (BitVec.ofNat w x).setWidth 32).setWidth 64
  match n with
  | .b1 => part 8
  | .b2 => part 16
  | .b4 => (BitVec.ofNat 32 x).setWidth 64
  | .b8 => BitVec.ofNat 64 x

def settle (f : Loop.Flags) (choice : Flags) : Flags := fun b => (f b).getD (choice b)

/-- All sixteen architectural conditions, by the low opcode nibble. -/
def holds (f : Flags) (cc : Nat) : Bool :=
  let yes := match cc / 2 with
    | 0 => f .OF | 1 => f .CF | 2 => f .ZF | 3 => f .CF || f .ZF
    | 4 => f .SF | 5 => f .PF | 6 => f .SF != f .OF
    | _ => f .ZF || (f .SF != f .OF)
  if cc % 2 = 0 then yes else !yes

theorem holds_cc (f : Flags) (c : Asm.Testcond) :
    holds f (cc c) = Machine.condition f (cc c) := by
  cases c <;> simp only [holds, cc, Machine.condition] <;>
    cases f .ZF <;> cases f .OF <;> cases f .SF <;> cases f .CF <;> rfl

/-! ## Scalar floating point

IEEE arithmetic is that of CompCert's `Float` and `Float32'`, with rounding
to nearest and the NaN results of SSE2. So the state assumes the control
word (MXCSR) of the ABI: exceptions masked, no flush to zero. -/

def Calc.double : Calc → Float → Float → Float
  | .add => Float.add | .mul => Float.mul | .sub => Float.sub | .div => Float.div

def Calc.single : Calc → Float32' → Float32' → Float32'
  | .add => Float32'.add | .mul => Float32'.mul | .sub => Float32'.sub | .div => Float32'.div

/-- The low 64 bits of a register after an operation in single precision,
    which leaves the other bits alone. -/
def single (x : Word) (v : LCC.Int32) : Word := (x >>> 32) <<< 32 ||| v.setWidth 64

/-- Comparison in both precisions. Unordered operands set all three flags. -/
def orderFlags (equal atLeast ordered : Bool) : Flags
  | .ZF => equal || !ordered
  | .CF => !atLeast
  | .PF => !ordered
  | _ => false

/-- Truncation, and the most negative number when the result does not fit. -/
def fits {w : Nat} (x : Option (BitVec w)) : BitVec w := x.getD (BitVec.intMin w)

section Arithmetic
variable {w : Nat}

def resultFlags (v : BitVec w) (carry : Bool) (overflow : Option Bool) : Loop.Flags
  | .ZF => some (v == 0)
  | .SF => some v.msb
  | .PF => some ((List.range 8).foldl (fun p i => p != v.getLsbD i) true)
  | .CF => some carry
  | .OF => overflow

def subFlags (x y : BitVec w) : Loop.Flags :=
  resultFlags (x-y) (x.toNat < y.toNat) (some (x.msb != y.msb && x.msb != (x-y).msb))

def addFlags (x y : BitVec w) : Loop.Flags :=
  resultFlags (x+y) ((x+y).toNat < x.toNat) (some (x.msb == y.msb && x.msb != (x+y).msb))

def logicFlags (v : BitVec w) : Loop.Flags := resultFlags v false (some false)

/-- Result, whether it is written back, and flags. -/
def Alu.apply (k : Alu) (x y : BitVec w) : Option (BitVec w) × Loop.Flags :=
  match k with
  | .add => (some (x+y),addFlags x y)
  | .sub => (some (x-y),subFlags x y)
  | .cmp => (none,subFlags x y)
  | .and => (some (x &&& y),logicFlags (x &&& y))
  | .or => (some (x ||| y),logicFlags (x ||| y))
  | .xor => (some (x ^^^ y),logicFlags (x ^^^ y))
  | .test => (none,logicFlags (x &&& y))

/-- Only CF and OF are defined after a multiplication. -/
def mulFlags (overflow : Bool) : Loop.Flags
  | .CF | .OF => some overflow
  | _ => none

/-- Shift by an already masked count, with the new flag bank. A zero count
    leaves the flags alone. OF is defined for a count of one only. A
    rotation changes CF and OF and keeps the other three. -/
def Shift.apply (k : Shift) (x : BitVec w) (n : Nat) (old choice : Flags) : BitVec w × Flags :=
  let v := match k with
    | .shl => x <<< n | .shr => x >>> n | .sar => x.sshiftRight n | .ror => x.rotateRight n
  let carry := match k with
    | .shl => x.getLsbD (w-n) | .ror => v.msb | _ => x.getLsbD (n-1)
  let one := match k with
    | .shl => v.msb != carry | .shr => x.msb | .sar => false
    | .ror => v.msb != v.getLsbD (w-2)
  let overflow := if n = 1 then some one else none
  (v, if n = 0 then old else match k with
    | .ror => fun f => match f with
        | .CF => carry | .OF => overflow.getD (choice .OF) | _ => old f
    | _ => settle (resultFlags v carry overflow) choice)

/-- Quotient and remainder of a double-width dividend. A zero divisor and
    a quotient outside the operand width raise #DE, here `none`. -/
def divide (sign : Bool) (hi lo d : BitVec w) : Option (BitVec w × BitVec w) :=
  if d = 0 then none
  else if sign then
    let n : Int := hi.toInt * (2^w : Nat) + lo.toNat
    let q := n.tdiv d.toInt
    if -(2^(w-1) : Nat) ≤ q ∧ q < (2^(w-1) : Nat) then
      some (BitVec.ofInt w q,BitVec.ofInt w (n.tmod d.toInt)) else none
  else
    let n := hi.toNat * 2^w + lo.toNat
    if n / d.toNat < 2^w then
      some (BitVec.ofNat w (n / d.toNat),BitVec.ofNat w (n % d.toNat)) else none

/-- Low and high halves of the double-width product, and whether the high
    half carries information. -/
def multiply (sign : Bool) (x y : BitVec w) : BitVec w × BitVec w × Bool :=
  if sign then
    let z := x.toInt * y.toInt
    (BitVec.ofInt w z,BitVec.ofInt w (z / (2^w : Nat)),(BitVec.ofInt w z).toInt != z)
  else
    let z := x.toNat * y.toNat
    (BitVec.ofNat w z,BitVec.ofNat w (z / 2^w),decide (2^w ≤ z))

end Arithmetic

def Source.value (s : Source) (regs : Reg → Word) : Word :=
  match s with
  | .reg r => regs r
  | .imm n => BitVec.ofInt 64 n

def Count.value (c : Count) (regs : Reg → Word) : Nat :=
  match c with
  | .imm n => n
  | .cl => (regs 1).toNat % 256

/-- An operation on a computed address. -/
def Move.exec (m : Move) (p : Word) (s : State) : State :=
  match m with
  | .loadV n d => { s with xmm := set s.xmm d (n.extend false (read s.mem p.toNat n.bytes)) }
  | .storeV n x => { s with mem := write s.mem p.toNat (digits n.bytes (s.xmm x).toNat) }
  | .mask xor d =>
    let y := BitVec.ofNat 64 (read s.mem p.toNat 8)
    { s with xmm := set s.xmm d (if xor then s.xmm d ^^^ y else s.xmm d &&& y) }
  | .load n sign d => { s with regs := set s.regs d (n.extend sign (read s.mem p.toNat n.bytes)) }
  | .merge n d =>
    let old := (s.regs d).toNat
    { s with regs := set s.regs d (BitVec.ofNat 64 (read s.mem p.toNat n.bytes + 256^n.bytes * (old / 256^n.bytes))) }
  | .store n x => { s with mem := write s.mem p.toNat (digits n.bytes (s.regs x).toNat) }
  | .lea d => { s with regs := set s.regs d p }

/-- Scalar operations on vector registers. -/
def Vector.exec (k : Vector) (s : State) : State :=
  let x := s.xmm
  let double (r : Reg) := Float.of_bits (x r)
  let float (r : Reg) := Float32'.of_bits (low (x r))
  match k with
  | .copy d r => { s with xmm := set x d (x r) }
  | .xor d r => { s with xmm := set x d (x d ^^^ x r) }
  | .arith true k d r => { s with xmm := set x d (Float.to_bits (k.double (double d) (double r))) }
  | .arith false k d r => { s with xmm := set x d (single (x d) (Float32'.to_bits (k.single (float d) (float r)))) }
  | .sqrt d r => { s with xmm := set x d (Float.to_bits (Float.sqrt (double r))) }
  | .compare true a b =>
    let (a,b) := (double a,double b)
    { s with flags := orderFlags (Float.cmp .Ceq a b) (Float.cmp .Cge a b) (Float.ordered a b) }
  | .compare false a b =>
    let (a,b) := (float a,float b)
    { s with flags := orderFlags (Float32'.cmp .Ceq a b) (Float32'.cmp .Cge a b) (Float32'.ordered a b) }
  | .toSingle d r => { s with xmm := set x d (single (x d) (Float32'.to_bits (Float.to_single (double r)))) }
  | .toDouble d r => { s with xmm := set x d (Float.to_bits (Float.of_single (float r))) }
  | .ofInt true wide d r =>
    let v := if wide then Float.of_long (s.regs r) else Float.of_int (low (s.regs r))
    { s with xmm := set x d (Float.to_bits v) }
  | .ofInt false wide d r =>
    let v := if wide then Float32'.of_long (s.regs r) else Float32'.of_int (low (s.regs r))
    { s with xmm := set x d (single (x d) (Float32'.to_bits v)) }
  | .toInt true wide d r =>
    let v := double r
    { s with regs := if wide then set s.regs d (fits (Float.to_long v)) else set32 s.regs d (fits (Float.to_int v)) }
  | .toInt false wide d r =>
    let v := float r
    { s with regs := if wide then set s.regs d (fits (Float32'.to_long v)) else set32 s.regs d (fits (Float32'.to_int v)) }

/-- String moves of elements of w bytes. Every element is read after the
    ones before it are written. Addresses increase: the direction flag is not
    in the state and taken to be clear, as the ABI has it at every call. -/
def transfer (w : Nat) : Nat → Word → Word → State → State
  | 0, _, _, s => s
  | n+1, src, dst, s => transfer w n (src + BitVec.ofNat 64 w) (dst + BitVec.ofNat 64 w)
      { s with mem := write s.mem dst.toNat (Machine.fetch s.mem src.toNat w) }

/-- The bytes in the opposite order. -/
def reversed {w : Nat} (x : BitVec w) : BitVec w := BitVec.ofNat w (unsigned (digits (w/8) x.toNat).reverse)

/-- One instruction, given the address of its successor. -/
def Op.exec (op : Op) (next : Word) (choice : Flags) (s : State) : Option State :=
  let r := s.regs
  let t := { s with rip := next }
  match op with
  | .mov wide d x => some { t with regs := if wide then set r d (r x) else set32 r d (low (r x)) }
  | .literal d n => some { t with regs := set r d n }
  | .lea32 d a => some { t with regs := set32 r d (a.eval32 r) }
  | .lea64 d a => some { t with regs := set r d (a.eval r) }
  | .load wide d a =>
    let p := (a.eval r).toNat
    if wide then some { t with regs := set r d (BitVec.ofNat 64 (read s.mem p 8)) }
    else some { t with regs := set32 r d (BitVec.ofNat 32 (read s.mem p 4)) }
  | .store wide a x =>
    let p := (a.eval r).toNat
    some { t with mem := write s.mem p (digits (if wide then 8 else 4) (r x).toNat) }
  | .alu wide k d src =>
    if wide then
      let (v,f) := k.apply (r d) (src.value r)
      some { t with regs := (v.map (set r d)).getD r, flags := settle f choice }
    else
      let (v,f) := k.apply (low (r d)) (low (src.value r))
      some { t with regs := (v.map (set32 r d)).getD r, flags := settle f choice }
  | .unary wide .not d =>
    some { t with regs := if wide then set r d (~~~ r d) else set32 r d (~~~ low (r d)) }
  | .unary wide .swap d =>
    some { t with regs := if wide then set r d (reversed (r d)) else set32 r d (reversed (low (r d))) }
  | .unary wide .neg d =>
    if wide then some { t with regs := set r d (-(r d)), flags := settle (subFlags 0 (r d)) choice }
    else some { t with regs := set32 r d (-(low (r d))), flags := settle (subFlags 0 (low (r d))) choice }
  | .mul wide d x factor =>
    if wide then
      let (v,_,o) := multiply true (r x) ((factor.map (BitVec.ofInt 64)).getD (r d))
      some { t with regs := set r d v, flags := settle (mulFlags o) choice }
    else
      let (v,_,o) := multiply true (low (r x)) ((factor.map (BitVec.ofInt 32)).getD (low (r d)))
      some { t with regs := set32 r d v, flags := settle (mulFlags o) choice }
  | .mulPair wide sign x =>
    if wide then
      let (v,h,o) := multiply sign (r 0) (r x)
      some { t with regs := set (set r 0 v) 2 h, flags := settle (mulFlags o) choice }
    else
      let (v,h,o) := multiply sign (low (r 0)) (low (r x))
      some { t with regs := set32 (set32 r 0 v) 2 h, flags := settle (mulFlags o) choice }
  | .divPair wide sign x =>
    if wide then (divide sign (r 2) (r 0) (r x)).map fun (q,m) =>
      { t with regs := set (set r 0 q) 2 m, flags := choice }
    else (divide sign (low (r 2)) (low (r 0)) (low (r x))).map fun (q,m) =>
      { t with regs := set32 (set32 r 0 q) 2 m, flags := choice }
  | .extend wide =>
    if wide then some { t with regs := set r 2 ((r 0).sshiftRight 63) }
    else some { t with regs := set32 r 2 ((low (r 0)).sshiftRight 31) }
  | .shift wide k d c =>
    if wide then
      let (v,f) := k.apply (r d) (c.value r % 64) s.flags choice
      some { t with regs := set r d v, flags := f }
    else
      let (v,f) := k.apply (low (r d)) (c.value r % 32) s.flags choice
      some { t with regs := set32 r d v, flags := f }
  | .cmov c d x => some { t with regs := if holds s.flags c then set r d (r x) else r }
  | .setcc c d =>
    let v : Word := (r d >>> 8) <<< 8 ||| (if holds s.flags c then 1 else 0)
    some { t with regs := set r d v }
  | .movzb d x => some { t with regs := set r d ((r x).setWidth 8 |>.setWidth 64) }
  | .narrow n sign d x => some { t with regs := set r d (n.extend sign (r x).toNat) }
  | .move m a => some (m.exec (a.eval r) t)
  | .rip m d => some (m.exec (next + BitVec.ofInt 64 d) t)
  | .movslq d x => some { t with regs := set r d ((low (r x)).signExtend 64) }
  | .widen d a =>
    let v := BitVec.ofNat 32 (read s.mem (a.eval r).toNat 4)
    some { t with regs := set r d (v.signExtend 64) }
  | .shld d x n =>
    let n := n % 32
    let v := low (r d) <<< n ||| low (r x) >>> (32 - n)
    some { t with
      regs := set32 r d (if n = 0 then low (r d) else v)
      flags := if n = 0 then s.flags else settle (resultFlags v ((low (r d)).getLsbD (32-n)) none) choice }
  | .constant k d disp =>
    let x := BitVec.ofNat 64 (read s.mem (next + BitVec.ofInt 64 disp).toNat 8)
    match k with
    | some k =>
      let (v,f) := k.apply (r d) x
      some { t with regs := (v.map (set r d)).getD r, flags := settle f choice }
    | none =>
      let (v,_,o) := multiply true (r d) x
      some { t with regs := set r d v, flags := settle (mulFlags o) choice }
  | .constantV k d disp =>
    let x := s.xmm
    let a := Float.of_bits (x d)
    let b := Float.of_bits (BitVec.ofNat 64 (read s.mem (next + BitVec.ofInt 64 disp).toNat 8))
    match k with
    | some k => some { t with xmm := set x d (Float.to_bits (k.double a b)) }
    | none => some { t with flags := orderFlags (Float.cmp .Ceq a b) (Float.cmp .Cge a b) (Float.ordered a b) }
  | .vector k => some (k.exec t)
  | .movs rep n =>
    let count := if rep then (r 1).toNat else 1
    let d := BitVec.ofNat 64 (n.bytes * count)
    let moved := set (set r 6 (r 6 + d)) 7 (r 7 + d)
    some { t with regs := if rep then set moved 1 0 else moved, mem := (transfer n.bytes count (r 6) (r 7) s).mem }
  | .jmp c disp =>
    let taken := (c.map (holds s.flags)).getD true
    some { s with rip := if taken then next + BitVec.ofInt 64 disp else next }
  | .call disp =>
    let p := r rsp - 8
    some { s with
      rip := next + BitVec.ofInt 64 disp
      regs := set r rsp p
      mem := write s.mem p.toNat (digits 8 next.toNat) }
  | .callReg x =>
    let p := r rsp - 8
    some { s with
      rip := r x
      regs := set r rsp p
      mem := write s.mem p.toNat (digits 8 next.toNat) }
  | .jmpReg x => some { s with rip := r x }
  | .ret =>
    some { s with
      rip := BitVec.ofNat 64 (read s.mem (r rsp).toNat 8)
      regs := set r rsp (r rsp + 8) }

/-- An instruction has at most fifteen bytes. The fetch ignores which
    symbol, section or file they came from. -/
def step (choice : Flags) (s : State) : Option State :=
  (decode.run (Machine.fetch s.mem s.rip.toNat 15)).bind fun i =>
    i.op.exec (s.rip + BitVec.ofNat 64 i.size) choice s

/-- Finite execution up to the *first* state satisfying `stop`, with all
    instruction addresses. `choices` is indexed by dynamic step, so two
    visits to one address can leave different undefined flags. -/
inductive Run (stop : State → Prop) : (Nat → Flags) → State → List Word → State → Prop
  | done {choices s} (h : stop s) : Run stop choices s [] s
  | more {choices s t pcs u} (go : ¬ stop s) (one : step (choices 0) s = some t)
      (rest : Run stop (fun i => choices (i+1)) t pcs u) : Run stop choices s (s.rip :: pcs) u

theorem Run.unique {stop choices s pcs t pcs' t'}
    (a : Run stop choices s pcs t) (b : Run stop choices s pcs' t') : pcs = pcs' ∧ t = t' := by
  induction a generalizing pcs' t' with
  | done h =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | more go => exact (go h).elim
  | more go one _ ih =>
    cases b with
    | done h => exact (go h).elim
    | more _ one' rest =>
      cases Option.some.inj (one.symm.trans one')
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

/-- Execution without a stopping condition, used to build a `Run`. -/
inductive Steps (stop : State → Prop) : (Nat → Flags) → State → List Word → State → Prop
  | nil {choices s} : Steps stop choices s [] s
  | cons {choices s t pcs u} (go : ¬ stop s) (one : step (choices 0) s = some t)
      (rest : Steps stop (fun i => choices (i+1)) t pcs u) : Steps stop choices s (s.rip :: pcs) u

theorem Steps.append {stop choices s xs t ys u} (a : Steps stop choices s xs t)
    (b : Steps stop (fun i => choices (i + xs.length)) t ys u) :
    Steps stop choices s (xs ++ ys) u := by
  induction a with
  | nil => exact b
  | cons go one _ ih =>
    refine .cons go one (ih ?_)
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using b

theorem Steps.finish {stop choices s xs t} (a : Steps stop choices s xs t) (h : stop t) :
    Run stop choices s xs t := by
  induction a with
  | nil => exact .done h
  | cons go one _ ih => exact .more go one (ih h)

/-- The same execution as a computable function, for differential tests. -/
def simulate (stop : State → Bool) (choices : Nat → Flags) : Nat → Nat → State →
    List Word → Option (List Word × State)
  | 0, _, _, _ => none
  | fuel+1, i, s, pcs =>
    if stop s then some (pcs.reverse,s)
    else match step (choices i) s with
      | some t => simulate stop choices fuel (i+1) t (s.rip :: pcs)
      | none => none

end LCC.Binary.Calls
