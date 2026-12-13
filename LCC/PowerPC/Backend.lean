/-
  Unified entry to the verified register-only and memory leaf compilers.
  The mode specifies the instruction subset and which ABI registers hold
  inputs and outputs. The byte stream includes a final branch to LR.
-/
import LCC.PowerPC.IntegerTargetproof
import LCC.PowerPC.Floatingproof
import LCC.PowerPC.Storesproof

namespace LCC.PowerPC.Backend

inductive Mode where
  | words (arity : Nat)
  | longs
  | choose
  | floating (sig : Signature)
  | load
  | store
  deriving DecidableEq

structure Image (c : Config) where
  mode : Mode
  bytes : List Byte

/-- Any mismatch within a recognized signature fails at that compiler. -/
def compile (c : Config) (f : Cminor.Function) : Option (Image c) :=
  if f.fn_sig = Long.sig then
    (Long.compile c f).map (Image.mk .longs)
  else if f.fn_sig = Select.sig then
    (Select.compile c f).map (Image.mk .choose)
  else if f.fn_sig = Loads.sig then
    (Loads.compile f).map (Image.mk .load)
  else if f.fn_sig = Stores.sig then
    (Stores.compile f).map (Image.mk .store)
  else if f.fn_sig.sig_res = .Xfloat ∨ f.fn_sig.sig_res = .Xsingle then
    (Floating.compile f).map (Image.mk (.floating f.fn_sig))
  else (Encoding.compileBytes f).map (Image.mk (.words f.fn_params.length))

/-- A GPR can be a raw integer register (including arbitrary high bits on
    PPC64) or an abstract CompCert pointer with a target-width offset. -/
inductive GValue (c : Config) where
  | raw (bits : Int64)
  | ptr (block : Block) (ofs : c.target.Ptrofs)

structure Entry (c : Config) where
  gpr : Asm.GPR → GValue c
  fpr : Floating.Regs c
  carry : Int32
  equal : Bool

variable {c : Config}

def Entry.values (e : Entry c) : Loads.Regs c :=
  fun r => match e.gpr r with
    | .raw n => .int (I64.loword n)
    | .ptr b d => .ptr b d

/-- Non-numeric inputs are rejected by accepts before using this projection. -/
def Entry.raw (e : Entry c) : Long.Native.Regs :=
  fun r => match e.gpr r with
    | .raw n => n
    | .ptr .. => 0

def Entry.words (e : Entry c) := Long.Native.words e.raw

def Entry.numeric (e : Entry c) (r : Asm.GPR) : Bool :=
  match e.gpr r with
  | .raw _ => true
  | .ptr .. => false

def args (e : Entry c) : Mode → List Val
  | .words n => Leaf.inputs e.words (Leaf.workRegs.take n)
  | .longs => [.Vlong (Long.pair e.words 3 4), .Vlong (Long.pair e.words 5 6)]
  | .choose => [.Vint (e.words 3), .Vint (e.words 4), .Vint (e.words 5)]
  | .floating _ => [(e.fpr 1).toVal, (e.fpr 2).toVal]
  | .load => [(e.values 3).toVal]
  | .store => [(e.values 3).toVal, (e.values 4).toVal]

def accepts (e : Entry c) : Mode → Bool
  | .words n => (Leaf.workRegs.take n).all e.numeric
  | .longs => [3,4,5,6].all e.numeric
  | .choose => [3,4,5].all e.numeric &&
      decide (e.words 3 = I32.zero ∨ e.words 3 = I32.one)
  | .floating sig => Target.Cminor.acceptArgs c.target (args e (.floating sig)) sig.sig_args
  | .load => !(e.numeric 3)
  | .store => !(e.numeric 3) && e.numeric 4

/-- Execute the actual bytes selected for this mode. Only the return
    value and observable memory are projected out of the final state. -/
def run (image : Image c) (e : Entry c) (m : Target.Memory c.target) :
    Option (Val × Target.Memory c.target) :=
  if accepts e image.mode then
    match image.mode with
    | .words _ =>
      (Encoding.runBytes image.bytes e.words).map fun rs => (.Vint (rs 3),m)
    | .longs =>
      (Long.runBytes c image.bytes e.raw e.carry).map fun rs =>
        (.Vlong (Long.pair rs 3 4),m)
    | .choose =>
      (Select.runBytes c image.bytes ⟨e.words,e.equal⟩).map fun rs => (.Vint (rs 3),m)
    | .floating _ =>
      (Floating.runBytes c image.bytes e.fpr).map fun rs => ((rs 1).toVal,m)
    | .load =>
      (Loads.runBytes c m image.bytes e.values).map fun rs => ((rs 3).toVal,m)
    | .store =>
      (Stores.runBytes c image.bytes (e.values,m)).map fun s => ((s.1 3).toVal,s.2)
  else none

end LCC.PowerPC.Backend
