/- From C to a static Linux executable for 32-bit ARM, without assembler,
   linker or C library. The front end up to CompCert C is not verified. -/
import LCC.ARM.Machine.Image
import LCC.ARM.Machine.Elf

namespace LCC.ARM.Pipeline

open LCC.Smallstep

/-- The ELF file of a complete program that needs `size` bytes of stack. With
    `check`, that is enough for the program. -/
def executable (o : Options) (size : Nat) (check : Bool) (s : Source o.cfg) : Except String ByteArray :=
  if o.cfg.thumb then .error "executables are for ARM state, not Thumb"
  else (code o size check s).bind fun p => (@place A32.Elf.caller o.cfg A32.Elf.codeStart size p).bind fun r =>
    match A32.Elf.write r with
    | some f => .ok f
    | none => .error "the executable file is not as expected"

variable {o : Options} {s : Source o.cfg} {size : Nat} {f : ByteArray} {start : A32.MState}

theorem executable_ok {check : Bool} (h : executable o size check s = .ok f) :
    ∃ p r, code o size check s = .ok p ∧ @place A32.Elf.caller o.cfg A32.Elf.codeStart size p = .ok r ∧ A32.Elf.write r = some f := by
  unfold executable at h
  split at h <;> try contradiction
  cases hp : code o size check s with
  | error => rw [hp] at h; cases h
  | ok p =>
    rw [hp] at h
    change (@place A32.Elf.caller o.cfg A32.Elf.codeStart size p).bind _ = _ at h
    cases hr : @place A32.Elf.caller o.cfg A32.Elf.codeStart size p with
    | error => rw [hr] at h; cases h
    | ok r =>
      rw [hr] at h
      change (match A32.Elf.write r with | some f => _ | none => _) = _ at h
      split at h <;> cases h
      exact ⟨p,r,rfl,hr,by assumption⟩

/-- A Linux process that executes the file `f`, from its first state on. -/
def process (o : Options) (f : ByteArray) (size : Nat) (s : Source o.cfg) (start : A32.MState) : Semantics :=
  A32.process o.cfg.target (A32.Elf.zones f size (start.x 13)) (letI := @Upper.syscalls ⟨o.cfg⟩; (semantics s.whole).symbolenv) start

/-- Every behaviour of a process that runs the executable is one that C allows
    for the program, with the low byte of the result as its exit status, or
    continues one in which the C program goes wrong. In particular the
    process of a safe program never meets an instruction that the machine does
    not know, reads or writes only where its segments or the stack permit it,
    and executes only addresses of the text segment. -/
theorem executable_correct (h : executable o size true s = .ok f) (started : A32.Elf.Started f size start) :
    letI := @Upper.syscalls ⟨o.cfg⟩
    BackwardSimulation (A32.status (semantics s.whole)) (process o f size s start) := by
  letI := @Upper.syscalls ⟨o.cfg⟩
  obtain ⟨p,r,hp,hr,hf⟩ := executable_ok h
  obtain ⟨first,wrapped,launch⟩ := A32.Elf.started_launch (t := o.cfg.target) hf started
  letI := A32.Elf.caller
  obtain ⟨-,empty,loads⟩ := place_ok hr
  exact A32.process_backward (code_correct hp hr launch) (A32.closed_entry loads empty) wrapped

/-- Without the check, `size` bytes of stack are assumed to be enough. -/
theorem executable_runnable (h : executable o size false s = .ok f) (started : A32.Elf.Started f size start)
    (enough : letI := A32.byteOffsets; letI := A32.Elf.caller; Runnable o s.whole (Events.external_call o.cfg Events.syscalls) size) :
    letI := @Upper.syscalls ⟨o.cfg⟩
    BackwardSimulation (A32.status (semantics s.whole)) (process o f size s start) := by
  letI := @Upper.syscalls ⟨o.cfg⟩
  obtain ⟨p,r,hp,hr,hf⟩ := executable_ok h
  obtain ⟨first,wrapped,launch⟩ := A32.Elf.started_launch (t := o.cfg.target) hf started
  letI := A32.Elf.caller
  obtain ⟨-,empty,loads⟩ := place_ok hr
  exact A32.process_backward (code_runnable hp hr launch enough) (A32.closed_entry loads empty) wrapped

/-- A C program that never goes wrong, in no evaluation order, has only its
    own behaviours as a process. -/
theorem executable_safe (h : executable o size true s = .ok f) (started : A32.Elf.Started f size start) {b : ProgramBehavior}
    (safe : letI := @Upper.syscalls ⟨o.cfg⟩; ∀ b, ProgramBehaves (A32.status (semantics s.whole)) b → not_wrong b)
    (run : ProgramBehaves (process o f size s start) b) :
    letI := @Upper.syscalls ⟨o.cfg⟩
    ProgramBehaves (A32.status (semantics s.whole)) b :=
  letI := @Upper.syscalls ⟨o.cfg⟩
  backward_simulation_same_safe_behavior (executable_correct h started) safe run

end LCC.ARM.Pipeline
