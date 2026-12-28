/- Executables that write and read.

   `Executable.lean` and `Units.lean` again, for programs that call `putchar`
   and `getchar`. In the semantics of C the two functions are external calls
   with one event (`Services.lean`). In the process, the event is the answer
   of the kernel to `write` or `read` of one byte. The code of the two
   functions is part of the file. -/
import LCC.ARM.Machine.Units
import LCC.ARM.Machine.HostedLoader
import LCC.ARM.Upper.Services

namespace LCC.ARM.Pipeline

open LCC.Smallstep
open Upper (Conf)
open Upper.Bridge (Agree)

/-- Load a program from address `lo` on. Of the functions that it does not
    define it may use those of `Stubs.lean`, `putchar` and `getchar`. -/
def placeHosted [Caller] (cfg : Config) (lo size : Nat) (p : Asm.Program) : Except String A32.Loading :=
  if cfg.big_endian then .error "images are little-endian"
  else if cfg.hardware_idiv then .error "images have no instruction for division"
  else if p.prog_defs.any fun x => match x.2 with | .Gvar v => v.gvar_init.isEmpty | _ => false then
    .error "the program needs a variable that it only declares"
  else match (A32.externals (Genv.globalenv p)).find? fun x => (A32.provided cfg.soft 0 x.2).isNone with
    | some (_,ef) => .error s!"the program needs {match ef with | .EF_external n _ | .EF_builtin n _ | .EF_runtime n _ => n | _ => "malloc or free"}"
    | none => match A32.loadHosted cfg.soft p lo size with
      | some r => .ok r
      | none => .error (if A32.quiet (Genv.globalenv p) then "the program has instructions without machine code, or is too large"
          else "the program has a volatile global variable, and the machine has only memory")

variable [Caller] {o : Options} {s : Source o.cfg} {lo size : Nat} {p : Asm.Program} {r : A32.Loading} {Z : A32.Zones} {start : A32.MState}

theorem placeHosted_ok {cfg : Config} (h : placeHosted cfg lo size p = .ok r) : A32.Plain cfg ∧
    (∀ x ∈ A32.externals (Genv.globalenv p), ∀ b, A32.provided cfg.soft b x.2 ≠ none) ∧ A32.loadHosted cfg.soft p lo size = some r := by
  unfold placeHosted at h
  split at h <;> try contradiction
  next little =>
    split at h <;> try contradiction
    next soft =>
      split at h <;> try contradiction
      split at h <;> try contradiction
      next known =>
        split at h <;> cases h
        refine ⟨⟨by simpa using little,by simpa using soft⟩,fun x hx b => A32.provided_some 0 b fun none => ?_,by assumption⟩
        exact List.find?_eq_none.mp known x hx (by rw [none]; rfl)

/-- The library of a process, with the answers of the kernel that the
    semantics of external calls admits. -/
abbrev hostedLibrary (cfg : Config) (Z : A32.Zones) (p : Asm.Program) (r : A32.Loading) : A32.Library :=
  A32.hosted cfg.soft cfg.target (A32.Typed (Genv.globalenv p).toSenv) r.cell Z r.entry

theorem hosted_surroundings {cfg : Config} (h : placeHosted cfg lo size p = .ok r) (launch : A32.Launch Z r size start) :
    letI : Conf := ⟨cfg⟩
    A32.Surroundings Events.hosted size p Z r.address (hostedLibrary cfg Z p r) start :=
  letI : Conf := ⟨cfg⟩
  let ⟨plain,known,loads⟩ := placeHosted_ok h
  let ⟨free,seen⟩ := A32.loadHosted_cell loads launch
  ⟨A32.hosted_faithful plain.little free seen fun _ _ h => known _ (A32.mem_externals h) _,A32.loadHosted_launch plain.little loads rfl launch⟩

/-- The code of the library is in memory, and the kernel answers with numbers. -/
theorem hosted_served {L : Semantics} {cfg : Config} (h : placeHosted cfg lo size p = .ok r) (launch : A32.Launch Z r size start)
    (sim : BackwardSimulation L (A32.semantics cfg.target (hostedLibrary cfg Z p r) Z (Adapter.symbols p) start)) :
    BackwardSimulation L (A32.served cfg.target Z (Adapter.symbols p) start) :=
  let ⟨_,known,loads⟩ := placeHosted_ok h
  let ⟨free,seen⟩ := A32.loadHosted_cell loads launch
  compose_backward_simulation A32.served_single
    (compose_backward_simulation A32.hosted_receptive.sr_traces sim A32.narrow_backward)
    (A32.served_backward (A32.loadHosted_supplied loads (fun x hx => known x hx _) launch) free seen)

/-- Code whose stack is checked, wherever it is placed. -/
theorem served_correct (hp : code o size true s = .ok p) (hr : placeHosted o.cfg lo size p = .ok r) (launch : A32.Launch Z r size start) :
    letI := @Upper.hosted ⟨o.cfg⟩
    BackwardSimulation (semantics s.whole) (A32.served o.cfg.target Z (Adapter.symbols p) start) := by
  letI := @Upper.hosted ⟨o.cfg⟩
  have := oracles_all (o := o) (s := s.whole) (stage := fun oracle t => A32.Plain Conf.cfg → Agree Events.hosted →
      A32.Surroundings Events.hosted size p Z r.address (hostedLibrary o.cfg Z p r) start → ExpandedC.buildWith oracle size t = .ok p →
      BackwardSimulation (ExpandedC.semantics t) (A32.running (hostedLibrary o.cfg Z p r) Z start p))
    fun _ _ plain A around h => A32.build_backward plain A Events.hosted_ok h around
  exact hosted_served hr launch (this (placeHosted_ok hr).1 (@Upper.hosted_agree ⟨o.cfg⟩) (hosted_surroundings hr launch) (checked_ok (show checked _ _ = _ from hp)))

/-- Without the check, `size` bytes of stack are assumed to be enough. -/
theorem served_runnable (hp : code o size false s = .ok p) (hr : placeHosted o.cfg lo size p = .ok r) (launch : A32.Launch Z r size start)
    (enough : letI := A32.byteOffsets; Runnable o s.whole (Events.external_call o.cfg Events.hosted) size) :
    letI := @Upper.hosted ⟨o.cfg⟩
    BackwardSimulation (semantics s.whole) (A32.served o.cfg.target Z (Adapter.symbols p) start) := by
  letI := @Upper.hosted ⟨o.cfg⟩
  have := oracles_all (o := o) (s := s.whole) (stage := fun oracle t => A32.Plain Conf.cfg → Agree Events.hosted →
      A32.Surroundings Events.hosted size p Z r.address (hostedLibrary o.cfg Z p r) start → ExpandedC.compileWith oracle t = .ok p →
      (letI := A32.byteOffsets; ExpandedC.Runnable oracle (Events.external_call Conf.cfg Events.hosted) t size) →
      BackwardSimulation (ExpandedC.semantics t) (A32.running (hostedLibrary o.cfg Z p r) Z start p))
    fun _ _ plain A around h enough => A32.compile_backward plain A Events.hosted_ok h enough around
  exact hosted_served hr launch (this (placeHosted_ok hr).1 (@Upper.hosted_agree ⟨o.cfg⟩) (hosted_surroundings hr launch) (checked_ok (show checked _ _ = _ from hp)) enough)

omit [Caller]

/-! ## Executables -/

/-- The ELF file of a complete program that needs `size` bytes of stack and
    may call `putchar` and `getchar`. With `check`, that is enough for the
    program. -/
def hostedFile (o : Options) (size : Nat) (check : Bool) (s : Source o.cfg) : Except String ByteArray :=
  if o.cfg.thumb then .error "executables are for ARM state, not Thumb"
  else (code o size check s).bind fun p => (@placeHosted A32.Elf.caller o.cfg A32.Elf.codeStart size p).bind fun r =>
    match A32.Elf.write r with
    | some f => .ok f
    | none => .error "the executable file is not as expected"

variable {f : ByteArray}

theorem hostedFile_ok {check : Bool} (h : hostedFile o size check s = .ok f) :
    ∃ p r, code o size check s = .ok p ∧ @placeHosted A32.Elf.caller o.cfg A32.Elf.codeStart size p = .ok r ∧ A32.Elf.write r = some f := by
  unfold hostedFile at h
  split at h <;> try contradiction
  cases hp : code o size check s with
  | error => rw [hp] at h; cases h
  | ok p =>
    rw [hp] at h
    change (@placeHosted A32.Elf.caller o.cfg A32.Elf.codeStart size p).bind _ = _ at h
    cases hr : @placeHosted A32.Elf.caller o.cfg A32.Elf.codeStart size p with
    | error => rw [hr] at h; cases h
    | ok r =>
      rw [hr] at h
      change (match A32.Elf.write r with | some f => _ | none => _) = _ at h
      split at h <;> cases h
      exact ⟨p,r,rfl,hr,by assumption⟩

/-- The file of `hostedFile`, if a process with `size` bytes of stack can
    start from it: `Elf.Started` holds for some state. A file for which no
    such state exists is not written, since the theorems below would say
    nothing about it. -/
def hostedExecutable (o : Options) (size : Nat) (check : Bool) (s : Source o.cfg) : Except String ByteArray :=
  (hostedFile o size check s).bind fun f =>
    if A32.Elf.startable f size then .ok f else .error "the address space has no room for this stack above the program"

theorem hostedExecutable_file {check : Bool} (h : hostedExecutable o size check s = .ok f) :
    hostedFile o size check s = .ok f ∧ A32.Elf.startable f size = true := by
  unfold hostedExecutable at h
  cases hf : hostedFile o size check s with
  | error e => rw [hf] at h; cases h
  | ok f' =>
    rw [hf] at h
    change (if _ then _ else _) = _ at h
    split at h <;> cases h
    exact ⟨rfl, by assumption⟩

theorem hostedExecutable_ok {check : Bool} (h : hostedExecutable o size check s = .ok f) :
    ∃ p r, code o size check s = .ok p ∧ @placeHosted A32.Elf.caller o.cfg A32.Elf.codeStart size p = .ok r ∧ A32.Elf.write r = some f :=
  hostedFile_ok (hostedExecutable_file h).1

/-- The premise `Started` of the theorems below can be met for every file
    that is written. -/
theorem hosted_startable {check : Bool} (h : hostedExecutable o size check s = .ok f) : ∃ start, A32.Elf.Started f size start :=
  A32.Elf.started_exists (hostedExecutable_file h).2

/-- A Linux process that executes the file `f`, from its first state on, and
    may write to its standard output and read from its standard input. -/
def conversing (o : Options) (f : ByteArray) (size : Nat) (s : Source o.cfg) (start : A32.MState) : Semantics :=
  A32.conversing o.cfg.target (A32.Elf.zones f size (start.x 13)) (letI := @Upper.hosted ⟨o.cfg⟩; (semantics s.whole).symbolenv) start

/-- Every behaviour of a process that runs the executable is one that C allows
    for the program, with the low byte of the result as its exit status, or
    continues one in which the C program goes wrong. The events are the bytes
    that the process writes and reads, with the answers of the kernel. In
    particular the process of a safe program never meets an instruction that
    the machine does not know, reads or writes only where its segments or the
    stack permit it, executes only addresses of the text segment, and asks the
    kernel for nothing but these two things and its end. -/
theorem hosted_correct (h : hostedExecutable o size true s = .ok f) (started : A32.Elf.Started f size start) :
    letI := @Upper.hosted ⟨o.cfg⟩
    BackwardSimulation (A32.status (semantics s.whole)) (conversing o f size s start) := by
  letI := @Upper.hosted ⟨o.cfg⟩
  obtain ⟨p,r,hp,hr,hf⟩ := hostedExecutable_ok h
  obtain ⟨first,wrapped,launch⟩ := A32.Elf.started_launch (t := o.cfg.target) hf started
  letI := A32.Elf.caller
  exact A32.conversing_backward (served_correct hp hr launch) wrapped

/-- Without the check, `size` bytes of stack are assumed to be enough. -/
theorem hosted_runnable (h : hostedExecutable o size false s = .ok f) (started : A32.Elf.Started f size start)
    (enough : letI := A32.byteOffsets; letI := A32.Elf.caller; Runnable o s.whole (Events.external_call o.cfg Events.hosted) size) :
    letI := @Upper.hosted ⟨o.cfg⟩
    BackwardSimulation (A32.status (semantics s.whole)) (conversing o f size s start) := by
  letI := @Upper.hosted ⟨o.cfg⟩
  obtain ⟨p,r,hp,hr,hf⟩ := hostedExecutable_ok h
  obtain ⟨first,wrapped,launch⟩ := A32.Elf.started_launch (t := o.cfg.target) hf started
  letI := A32.Elf.caller
  exact A32.conversing_backward (served_runnable hp hr launch enough) wrapped

/-- A C program that never goes wrong, in no evaluation order and with no
    answer of the kernel, has only its own behaviours as a process. -/
theorem hosted_safe (h : hostedExecutable o size true s = .ok f) (started : A32.Elf.Started f size start) {b : ProgramBehavior}
    (safe : letI := @Upper.hosted ⟨o.cfg⟩; ∀ b, ProgramBehaves (A32.status (semantics s.whole)) b → not_wrong b)
    (run : ProgramBehaves (conversing o f size s start) b) :
    letI := @Upper.hosted ⟨o.cfg⟩
    ProgramBehaves (A32.status (semantics s.whole)) b :=
  letI := @Upper.hosted ⟨o.cfg⟩
  backward_simulation_same_safe_behavior (hosted_correct h started) safe run

/-! ## Volatile variables of a process

    A volatile variable of CompCert C is a device: reading it is an event
    with any value. A process has no devices among its variables, and the
    loader refuses a program that reads or writes a volatile variable. The
    same C text with ordinary variables is another program, `settle p`, and
    the theorems above are about that program when the file is made from it:
    its volatile variables are memory, an access through a volatile type is a
    read or a write of memory, and nothing else changes. -/

/-- The program with every global variable as ordinary memory. -/
def settle [Conf] (p : ExpandedC.Program) : ExpandedC.Program :=
  { p with prog_defs := p.prog_defs.map fun x => (x.1, match x.2 with
      | .Gvar v => .Gvar { v with gvar_volatile := false }
      | d => d) }

/-- Does the program have a volatile global variable? -/
def unsettled [Conf] (p : ExpandedC.Program) : Bool :=
  p.prog_defs.any fun x => match x.2 with
    | .Gvar v => v.gvar_volatile
    | _ => false

theorem settle_same [Conf] {p : ExpandedC.Program} (h : unsettled p = false) : settle p = p := by
  have : ∀ x ∈ p.prog_defs, (x.1, match x.2 with | .Gvar v => Globdef.Gvar { v with gvar_volatile := false } | d => d) = x := by
    intro (i,d) hx
    cases d with
    | Gfun => rfl
    | Gvar v =>
      have : v.gvar_volatile = false := by
        have := List.any_eq_false.mp (show p.prog_defs.any _ = false from h) _ hx
        simpa using this
      cases v
      cases this
      rfl
  cases p
  simp only [settle]
  congr
  exact (List.map_congr_left this).trans (List.map_id _)

theorem settle_settled [Conf] (p : ExpandedC.Program) : unsettled (settle p) = false := by
  show (settle p).prog_defs.any _ = false
  refine List.any_eq_false.mpr fun x hx => ?_
  obtain ⟨⟨i,d⟩,-,rfl⟩ := List.mem_map.mp hx
  cases d <;> simp

def Source.settled {cfg : Config} (s : Source cfg) : Source cfg := { s with program := @settle ⟨cfg⟩ s.program }

def Source.unsettled {cfg : Config} (s : Source cfg) : Bool := @Pipeline.unsettled ⟨cfg⟩ s.program

/-! ## Several files -/

namespace Units

variable {s : Units o.cfg}

def settled {cfg : Config} (s : Units cfg) : Units cfg := { s with programs := each s.programs }
where each : NList (@ExpandedC.Program ⟨cfg⟩) → NList (@ExpandedC.Program ⟨cfg⟩)
  | .nbase p => .nbase (@settle ⟨cfg⟩ p)
  | .ncons p l => .ncons (@settle ⟨cfg⟩ p) (each l)

def unsettled {cfg : Config} (s : Units cfg) : Bool := any s.programs
where any : NList (@ExpandedC.Program ⟨cfg⟩) → Bool
  | .nbase p => @Pipeline.unsettled ⟨cfg⟩ p
  | .ncons p l => @Pipeline.unsettled ⟨cfg⟩ p || any l

/-- The ELF file of the linked program, which may call `putchar` and `getchar`. -/
def hostedFile (o : Options) (size : Nat) (s : Units o.cfg) : Except String ByteArray :=
  if o.cfg.thumb then .error "executables are for ARM state, not Thumb"
  else if s.linked.isNone then .error "the files do not link"
  else (s.build o size).bind fun p => (@placeHosted A32.Elf.caller o.cfg A32.Elf.codeStart size p).bind fun r =>
    match A32.Elf.write r with
    | some f => .ok f
    | none => .error "the executable file is not as expected"

theorem hostedFile_ok (h : hostedFile o size s = .ok f) :
    ∃ c p r, s.linked = some c ∧ (oracles o s fun oracle => ExpandedC.buildUnits oracle size) = .ok p ∧
      @placeHosted A32.Elf.caller o.cfg A32.Elf.codeStart size p = .ok r ∧ A32.Elf.write r = some f := by
  unfold hostedFile at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i some_
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (fun e : s.linked = none => some_ (by rw [e]; rfl))
  cases hp : s.build o size with
  | error => rw [hp] at h; cases h
  | ok p =>
    rw [hp] at h
    change (@placeHosted A32.Elf.caller o.cfg A32.Elf.codeStart size p).bind _ = _ at h
    cases hr : @placeHosted A32.Elf.caller o.cfg A32.Elf.codeStart size p with
    | error => rw [hr] at h; cases h
    | ok r =>
      rw [hr] at h
      change (match A32.Elf.write r with | some f => _ | none => _) = _ at h
      split at h <;> cases h
      refine ⟨c,p,r,hc,?_,hr,by assumption⟩
      unfold build at hp
      split at hp <;> cases hp
      assumption

/-- The file of `hostedFile`, if a process with `size` bytes of stack can
    start from it. -/
def hostedExecutable (o : Options) (size : Nat) (s : Units o.cfg) : Except String ByteArray :=
  (hostedFile o size s).bind fun f =>
    if A32.Elf.startable f size then .ok f else .error "the address space has no room for this stack above the program"

theorem hostedExecutable_file (h : hostedExecutable o size s = .ok f) :
    hostedFile o size s = .ok f ∧ A32.Elf.startable f size = true := by
  unfold hostedExecutable at h
  cases hf : hostedFile o size s with
  | error e => rw [hf] at h; cases h
  | ok f' =>
    rw [hf] at h
    change (if _ then _ else _) = _ at h
    split at h <;> cases h
    exact ⟨rfl, by assumption⟩

theorem hostedExecutable_ok (h : hostedExecutable o size s = .ok f) :
    ∃ c p r, s.linked = some c ∧ (oracles o s fun oracle => ExpandedC.buildUnits oracle size) = .ok p ∧
      @placeHosted A32.Elf.caller o.cfg A32.Elf.codeStart size p = .ok r ∧ A32.Elf.write r = some f :=
  hostedFile_ok (hostedExecutable_file h).1

/-- The premise `Started` can be met for every file that is written. -/
theorem hosted_startable (h : hostedExecutable o size s = .ok f) : ∃ start, A32.Elf.Started f size start :=
  A32.Elf.started_exists (hostedExecutable_file h).2

/-- Every behaviour of a process that runs the executable is one that C allows
    for the linked program, with the low byte of the result as its exit
    status, or continues one in which that program goes wrong. -/
theorem hosted_correct (h : hostedExecutable o size s = .ok f) (started : A32.Elf.Started f size start) :
    letI : Conf := ⟨o.cfg⟩
    letI := Upper.hosted
    ∃ c, s.linked = some c ∧ BackwardSimulation (A32.status (ExpandedC.semantics c))
      (A32.conversing o.cfg.target (A32.Elf.zones f size (start.x 13)) (ExpandedC.semantics c).symbolenv start) := by
  letI : Conf := ⟨o.cfg⟩
  letI := Upper.hosted
  obtain ⟨c,p,r,hc,hp,hr,hf⟩ := hostedExecutable_ok h
  obtain ⟨first,wrapped,launch⟩ := A32.Elf.started_launch (t := o.cfg.target) hf started
  letI := A32.Elf.caller
  have := oracles_all (o := o) (s := s) (stage := fun oracle ps => ∀ c, A32.Plain Conf.cfg → Agree Events.hosted →
      A32.Surroundings Events.hosted size p (A32.Elf.zones f size (start.x 13)) r.address
        (hostedLibrary o.cfg (A32.Elf.zones f size (start.x 13)) p r) first →
      Upper.link_list ps = some c → ExpandedC.buildUnits oracle size ps = .ok p →
      BackwardSimulation (ExpandedC.semantics c)
        (A32.running (hostedLibrary o.cfg (A32.Elf.zones f size (start.x 13)) p r) (A32.Elf.zones f size (start.x 13)) first p))
    fun _ _ c plain A around linked h => A32.buildUnits_backward plain A Events.hosted_ok h linked around
  exact ⟨c,hc,A32.conversing_backward (hosted_served hr launch (this c (placeHosted_ok hr).1 (@Upper.hosted_agree ⟨o.cfg⟩)
    (hosted_surroundings hr launch) hc hp)) wrapped⟩

/-- If the linked program `c` never goes wrong, in no evaluation order and
    with no answer of the kernel, its own behaviours are the only ones of the
    process. -/
theorem hosted_safe {c : @ExpandedC.Program ⟨o.cfg⟩} (h : hostedExecutable o size s = .ok f) (started : A32.Elf.Started f size start)
    (linked : s.linked = some c) {b : ProgramBehavior}
    (safe : letI : Conf := ⟨o.cfg⟩; letI := Upper.hosted; ∀ b, ProgramBehaves (A32.status (ExpandedC.semantics c)) b → not_wrong b)
    (run : letI : Conf := ⟨o.cfg⟩; letI := Upper.hosted
      ProgramBehaves (A32.conversing o.cfg.target (A32.Elf.zones f size (start.x 13)) (ExpandedC.semantics c).symbolenv start) b) :
    letI : Conf := ⟨o.cfg⟩
    letI := Upper.hosted
    ProgramBehaves (A32.status (ExpandedC.semantics c)) b := by
  letI : Conf := ⟨o.cfg⟩
  letI := Upper.hosted
  obtain ⟨c',hc,sim⟩ := hosted_correct h started
  cases linked.symm.trans hc
  exact backward_simulation_same_safe_behavior sim safe run

/-- The two facts about a file of several units in one statement: a first
    state exists, and from every first state the process is as
    `hosted_correct` says. -/
theorem hosted_process (h : hostedExecutable o size s = .ok f) :
    (∃ start, A32.Elf.Started f size start) ∧ ∀ start, A32.Elf.Started f size start →
      letI : Conf := ⟨o.cfg⟩
      letI := Upper.hosted
      ∃ c, s.linked = some c ∧ BackwardSimulation (A32.status (ExpandedC.semantics c))
        (A32.conversing o.cfg.target (A32.Elf.zones f size (start.x 13)) (ExpandedC.semantics c).symbolenv start) :=
  ⟨hosted_startable h, fun _ started => hosted_correct h started⟩

end Units

/-- The two facts about a written file in one statement: a first state
    exists, and from every first state the process is as `hosted_correct`
    says. What remains assumed is in the definitions: `Elf.Started` for what
    Linux does with the file, and `conversing` for the processor and the
    kernel. -/
theorem hosted_process (h : hostedExecutable o size true s = .ok f) :
    (∃ start, A32.Elf.Started f size start) ∧ ∀ start, A32.Elf.Started f size start →
      letI := @Upper.hosted ⟨o.cfg⟩
      BackwardSimulation (A32.status (semantics s.whole)) (conversing o f size s start) :=
  ⟨hosted_startable h, fun _ started => hosted_correct h started⟩

end LCC.ARM.Pipeline
