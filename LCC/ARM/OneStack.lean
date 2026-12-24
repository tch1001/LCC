/- Mach programs whose frames can share one stack block.

   Mach runs here with the calling convention of the assembly and with an
   empty block for the address of the first frame. The checks are what the
   next step, one stack block for all frames, needs. -/
import LCC.ARM.Kinds

namespace LCC.ARM.OneStack
open Mach

/-! ## The host -/

/-- The block that marks the end of the stack. -/
def endBlock (cfg : Config) (p : Mach.Program) : Block :=
  match Genv.init_mem cfg p with
  | some m => m.nextblock
  | none => .xH

def host [Caller] (cfg : Config) (p : Mach.Program) : Host where
  passage := some (physical cfg)
  sp := .Vptr (endBlock cfg p) I32.zero
  sp_type := trivial
  ra := Caller.address
  block := true
  strict := true

/-! ## Checks -/

/-- The copies of a call do not overwrite the address of the function. -/
def clears (cfg : Config) (sg : Signature) : Sum Mreg Ident → Bool
  | .inl r => (Asmexpand.argumentCopies cfg sg).all fun a => !a.touches r
  | .inr _ => true

def checkInstr (cfg : Config) (f : Function) : Instruction → Bool
  | .Mcall sg ros => clears cfg sg ros
  | .Mtailcall sg ros =>
      clears cfg sg ros &&
        decide (Asmexpand.resultCopies cfg sg = Asmexpand.resultCopies cfg f.fn_sig)
  | _ => true

def checkFunction (cfg : Config) (f : Function) : Bool :=
  f.fn_code.all (checkInstr cfg f) && decide (0 ≤ f.fn_stacksize) && decide (8 ∣ f.fn_stacksize) &&
    f.fn_sig.sig_cc.cc_vararg.isNone

/-- The function that a program starts returns an integer in `R0`. -/
def checkMain (cfg : Config) (p : Mach.Program) : Bool :=
  let ge := Genv.globalenv p
  match (Genv.symbols ge p.prog_main).bind (Genv.find_funct_ptr ge) with
  | some fd => decide (Asmexpand.resultCopies cfg (funsig fd) = [])
  | none => false

def checkProgram (cfg : Config) (p : Mach.Program) : Bool :=
  checkMain cfg p && p.prog_defs.all fun d =>
    match d.2 with
    | .Gfun (.Internal f) => checkFunction cfg f
    | _ => true

/-! ## Use of the stack -/

def frameSize (ge : genv) (fb : Block) : Int :=
  match Genv.find_funct_ptr ge fb with
  | some (.Internal f) => f.fn_stacksize
  | _ => 0

def used (ge : genv) : List Stackframe → Int
  | [] => 0
  | .Stackframe fb _ _ _ :: cs => frameSize ge fb + used ge cs

/-- The bytes in the frames of a state. -/
def depth (ge : genv) : State → Int
  | .State cs fb _ _ _ _ => frameSize ge fb + used ge cs
  | .Callstate cs _ _ _ | .Returnstate cs _ _ => used ge cs

def semantics [Caller] (cfg : Config) (ext : ExternalCall) (ra : Function → Code → Ptrofs → Prop)
    (p : Mach.Program) : Smallstep.Semantics :=
  letI := host cfg p
  Mach.semantics_of cfg ext ra p

/-- No run needs more than `size` bytes of stack. -/
def Fits [Caller] (cfg : Config) (ext : ExternalCall) (ra : Function → Code → Ptrofs → Prop)
    (p : Mach.Program) (size : Int) : Prop :=
  ∀ s t s', (semantics cfg ext ra p).initial_state s → (semantics cfg ext ra p).Star s t s' →
    depth (Genv.globalenv p) s' ≤ size

end LCC.ARM.OneStack
