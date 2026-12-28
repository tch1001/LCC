/- Complete C programs as memory images: from the output of the front end to
   the first state of a machine that runs the words of the program. No
   assembler or linker is involved. The front end up to CompCert C is not
   verified. -/
import LCC.ARM.PipelineProof
import LCC.ARM.Machine.Compiler
import LCC.ARM.Machine.Loader

namespace LCC.ARM.Pipeline

open LCC.Smallstep
open Upper (Conf)
open Upper.Bridge (Agree)

/-- A complete program, of which only `main` is visible outside. Functions
    that it declares and does not use disappear. -/
def whole [Conf] (p : ExpandedC.Program) : ExpandedC.Program := { p with prog_public := [p.prog_main] }

def Source.whole {cfg : Config} (s : Source cfg) : Source cfg := { s with program := @Pipeline.whole ⟨cfg⟩ s.program }

def base : Nat := 0x10000

/-- Load a program from address `lo` on. Of the functions that it does not
    define it may use those of `Stubs.lean`. -/
def place [Caller] (cfg : Config) (lo size : Nat) (p : Asm.Program) : Except String A32.Loading :=
  if cfg.big_endian then .error "images are little-endian"
  else if cfg.hardware_idiv then .error "images have no instruction for division"
  else if p.prog_defs.any fun x => match x.2 with | .Gvar v => v.gvar_init.isEmpty | _ => false then
    .error "the program needs a variable that it only declares"
  else match (A32.externals (Genv.globalenv p)).find? fun x => (A32.stub cfg.soft x.2).isNone with
    | some (_,ef) => .error s!"the program needs {match ef with | .EF_external n _ | .EF_builtin n _ | .EF_runtime n _ => n | _ => "malloc or free"}"
    | none => match A32.load cfg.soft p lo size with
      | some r => .ok r
      | none => .error (if A32.quiet (Genv.globalenv p) then "the program has instructions without machine code, or is too large"
          else "the program has a volatile global variable, and the machine has only memory")

/-- The code of a complete program for `size` bytes of stack. With `check`,
    that is enough for the program. -/
def code (o : Options) (size : Nat) (check : Bool) (s : Source o.cfg) : Except String Asm.Program :=
  if check then build o size s.whole else compile o s.whole

/-- The code and the first state. -/
def image [Caller] (o : Options) (size : Nat) (check : Bool) (s : Source o.cfg) : Except String (Asm.Program × A32.Loading) :=
  (code o size check s).bind fun p => (place o.cfg base size p).map (p,·)

variable [Caller] {o : Options} {s : Source o.cfg} {lo size : Nat} {p : Asm.Program} {r : A32.Loading} {Z : A32.Zones} {start : A32.MState}

theorem place_ok {cfg : Config} (h : place cfg lo size p = .ok r) : A32.Plain cfg ∧ A32.complete cfg.soft (Genv.globalenv p) ∧
    A32.load cfg.soft p lo size = some r := by
  unfold place at h
  split at h <;> try contradiction
  next little =>
    split at h <;> try contradiction
    next soft =>
      split at h <;> try contradiction
      split at h <;> try contradiction
      next known =>
        split at h <;> cases h
        refine ⟨⟨by simpa using little,by simpa using soft⟩,fun x hx none => ?_,by assumption⟩
        exact List.find?_eq_none.mp known x hx (by rw [none]; rfl)

theorem image_ok {check : Bool} (h : image o size check s = .ok (p,r)) : code o size check s = .ok p ∧ place o.cfg base size p = .ok r := by
  unfold image at h
  cases hp : code o size check s with
  | error => rw [hp] at h; cases h
  | ok q =>
    rw [hp] at h
    change (place o.cfg base size q).map _ = _ at h
    cases hr : place o.cfg base size q with
    | error => rw [hr] at h; cases h
    | ok => rw [hr] at h; cases h; exact ⟨rfl,hr⟩

/-- The machine that runs the image, which needs nothing from outside, with
    the rights `Z`. -/
def machine [Caller] (o : Options) (Z : A32.Zones) (p : Asm.Program) (start : A32.MState) : Semantics :=
  A32.semantics o.cfg.target A32.alone Z (Adapter.symbols p) start

/-- The library of the image. -/
abbrev library (cfg : Config) (Z : A32.Zones) (r : A32.Loading) : A32.Library := A32.runtime cfg.soft cfg.target Z r.entry

theorem place_surroundings {cfg : Config} (h : place cfg lo size p = .ok r) (launch : A32.Launch Z r size start) (calls : Calls) :
    letI : Conf := ⟨cfg⟩
    A32.Surroundings calls size p Z r.address (library cfg Z r) start :=
  letI : Conf := ⟨cfg⟩
  let ⟨plain,known,loads⟩ := place_ok h
  ⟨A32.runtime_faithful plain.little fun _ _ h => known.known h,A32.load_launch plain.little loads rfl launch⟩

/-- The code of the library is in memory. -/
theorem place_alone {L : Semantics} {cfg : Config} (h : place cfg lo size p = .ok r) (launch : A32.Launch Z r size start)
    (sim : BackwardSimulation L (A32.semantics cfg.target (library cfg Z r) Z (Adapter.symbols p) start)) :
    BackwardSimulation L (A32.semantics cfg.target A32.alone Z (Adapter.symbols p) start) :=
  compose_backward_simulation A32.alone_single sim (A32.alone_backward (A32.load_stocked (place_ok h).2.2 (place_ok h).2.1 launch))

/-- Code whose stack is checked, wherever it is placed. -/
theorem code_correct (hp : code o size true s = .ok p) (hr : place o.cfg lo size p = .ok r) (launch : A32.Launch Z r size start) :
    letI := @Upper.syscalls ⟨o.cfg⟩
    BackwardSimulation (semantics s.whole) (machine o Z p start) := by
  letI := @Upper.syscalls ⟨o.cfg⟩
  have := oracles_all (o := o) (s := s.whole) (stage := fun oracle t => A32.Plain Conf.cfg → Agree Events.syscalls →
      A32.Surroundings Events.syscalls size p Z r.address (library o.cfg Z r) start → ExpandedC.buildWith oracle size t = .ok p →
      BackwardSimulation (ExpandedC.semantics t) (A32.running (library o.cfg Z r) Z start p))
    fun _ _ plain A around h => A32.build_backward plain A Events.syscalls_ok h around
  exact place_alone hr launch (this (place_ok hr).1 (@Upper.syscalls_agree ⟨o.cfg⟩) (place_surroundings hr launch _) (checked_ok (show checked _ _ = _ from hp)))

/-- Without the check, `size` bytes of stack are assumed to be enough. -/
theorem code_runnable (hp : code o size false s = .ok p) (hr : place o.cfg lo size p = .ok r) (launch : A32.Launch Z r size start)
    (enough : letI := A32.byteOffsets; Runnable o s.whole (Events.external_call o.cfg Events.syscalls) size) :
    letI := @Upper.syscalls ⟨o.cfg⟩
    BackwardSimulation (semantics s.whole) (machine o Z p start) := by
  letI := @Upper.syscalls ⟨o.cfg⟩
  have := oracles_all (o := o) (s := s.whole) (stage := fun oracle t => A32.Plain Conf.cfg → Agree Events.syscalls →
      A32.Surroundings Events.syscalls size p Z r.address (library o.cfg Z r) start → ExpandedC.compileWith oracle t = .ok p →
      (letI := A32.byteOffsets; ExpandedC.Runnable oracle (Events.external_call Conf.cfg Events.syscalls) t size) →
      BackwardSimulation (ExpandedC.semantics t) (A32.running (library o.cfg Z r) Z start p))
    fun _ _ plain A around h enough => A32.compile_backward plain A Events.syscalls_ok h enough around
  exact place_alone hr launch (this (place_ok hr).1 (@Upper.syscalls_agree ⟨o.cfg⟩) (place_surroundings hr launch _) (checked_ok (show checked _ _ = _ from hp)) enough)

/-- For programs whose stack is checked: every behaviour of a machine that
    starts with the image in memory is one that C allows, or continues one in
    which the C program goes wrong. -/
theorem image_correct (h : image o size true s = .ok (p,r)) (launch : A32.Launch Z r size start) :
    letI := @Upper.syscalls ⟨o.cfg⟩
    BackwardSimulation (semantics s.whole) (machine o Z p start) :=
  code_correct (image_ok h).1 (image_ok h).2 launch

theorem image_runnable (h : image o size false s = .ok (p,r)) (launch : A32.Launch Z r size start)
    (enough : letI := A32.byteOffsets; Runnable o s.whole (Events.external_call o.cfg Events.syscalls) size) :
    letI := @Upper.syscalls ⟨o.cfg⟩
    BackwardSimulation (semantics s.whole) (machine o Z p start) :=
  code_runnable (image_ok h).1 (image_ok h).2 launch enough

/-- A C program that never goes wrong, in no evaluation order, has only its
    own behaviours on the machine. -/
theorem image_safe (h : image o size true s = .ok (p,r)) (launch : A32.Launch Z r size start) {b : ProgramBehavior}
    (safe : letI := @Upper.syscalls ⟨o.cfg⟩; ∀ b, ProgramBehaves (semantics s.whole) b → not_wrong b)
    (run : ProgramBehaves (machine o Z p start) b) :
    letI := @Upper.syscalls ⟨o.cfg⟩
    ProgramBehaves (semantics s.whole) b :=
  letI := @Upper.syscalls ⟨o.cfg⟩
  backward_simulation_same_safe_behavior (image_correct h launch) safe run

end LCC.ARM.Pipeline
