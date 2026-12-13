/-
  What a successful host-tool invocation actually tells us. In particular,
  a zero exit is not a certificate of translation or linking semantics.
-/
import LCC.Driver.RunPlanProof

namespace LCC.Driveraux

open Driver (io_bind_ok)

/-- The exact payload written in GNU mode can be recovered by LCC's GNU
    response lexer on the argument domain of CompCert's writer. The command
    name itself is excluded from the payload. -/
theorem responseFileContents_gnu (cmd : String) (args : List String)
    (safe : ∀ arg ∈ args, Responsefile.GnuArgument arg) :
    Responsefile.parseGNU (responseFileContents .Gnu (cmd :: args)) = args :=
  Responsefile.parseGNU_quoted args safe

/-- The executable spawned this child with the specified arguments and
    observed this exit code. With output redirection it also read the child
    pipe and passed exactly that string to the named file writer. -/
inductive ChildExit (cmd : String) (args : List String) :
    Option System.FilePath → Nat → Prop
  | inherited {w u t child code}
      (spawn : IO.Process.spawn { cmd, args := args.toArray } w = .ok child u)
      (wait : child.wait u = .ok code t) : ChildExit cmd args none code.toNat
  | piped {w u v z t child file text code}
      (spawn : IO.Process.spawn { cmd, args := args.toArray, stdout := .piped } w = .ok child u)
      (read : child.stdout.readToEnd u = .ok text v)
      (wait : child.wait v = .ok code z)
      (write : IO.FS.writeFile file text z = .ok () t) :
      ChildExit cmd args (some file) code.toNat

/-- The actual single argument supplied for a long command. -/
def responseArgument (style : response_file_style) (path : System.FilePath) : String :=
  (match style with | .Gnu => "@" | .Diab => "-@" | .Unsupported => "@") ++ path.toString

/-- A response file replaces only the arguments, preserving the requested
    tool. The call to write the encoded original arguments is recorded. No
    assumption is made about how a third-party tool interprets this file. -/
def ToolExit (cfg : Config) (stdout : Option System.FilePath) (args : List String)
    (code : Nat) : Prop :=
  ∃ cmd rest, args = cmd :: rest ∧
    if shouldUseResponseFile cfg args then
      ∃ path w u, IO.FS.writeFile path (responseFileContents cfg.responseFileStyle args)
        w = .ok () u ∧ ChildExit cmd [responseArgument cfg.responseFileStyle path] stdout code
    else ChildExit cmd rest stdout code

private theorem direct_exit (cfg : Config) (stdout : Option System.FilePath)
    (cmd : String) (args : List String) {w t code}
    (h : commandDirect cfg stdout (cmd :: args) w = .ok code t) :
    ChildExit cmd args stdout code := by
  unfold commandDirect at h
  obtain ⟨_, _, _, h₁⟩ := io_bind_ok h
  cases stdout with
  | none =>
    obtain ⟨child, _, hspawn, h₂⟩ := io_bind_ok h₁
    obtain ⟨status, _, hwait, h₃⟩ := io_bind_ok h₂
    cases h₃
    exact .inherited hspawn hwait
  | some path =>
    obtain ⟨child, _, hspawn, h₂⟩ := io_bind_ok h₁
    obtain ⟨text, _, hread, h₃⟩ := io_bind_ok h₂
    obtain ⟨status, _, hwait, h₄⟩ := io_bind_ok h₃
    obtain ⟨⟨⟩, _, hwrite, h₅⟩ := io_bind_ok h₄
    cases h₅
    exact .piped hspawn hread hwait hwrite

/-- Normal process dispatch, including verbose logging and the response-file
    branch, always observes the returned status on the child handle. -/
theorem command_exit (cfg : Config) (stdout : Option System.FilePath)
    (args : List String) {w t code}
    (h : command args stdout cfg w = .ok code t) : ToolExit cfg stdout args code := by
  unfold command at h
  cases args with
  | nil =>
    split at h <;> contradiction
  | cons cmd rest =>
    refine ⟨cmd, rest, rfl, ?_⟩
    by_cases hs : shouldUseResponseFile cfg (cmd :: rest)
    · rw [if_pos hs] at h ⊢
      unfold commandWithResponseFile at h
      obtain ⟨⟨handle, path⟩, _, _, h₁⟩ := io_bind_ok h
      obtain ⟨_, _, _, h₂⟩ := io_bind_ok h₁
      obtain ⟨⟨⟩, _, hwrite, h₃⟩ := io_bind_ok h₂
      obtain ⟨status, _, hdirect, h₄⟩ := io_bind_ok h₃
      obtain ⟨_, _, _, h₅⟩ := io_bind_ok h₄
      cases h₅
      exact ⟨path, _, _, hwrite, direct_exit cfg stdout cmd [_] hdirect⟩
    · rw [if_neg hs] at h ⊢
      exact direct_exit cfg stdout cmd rest h

end LCC.Driveraux

namespace LCC.Pipeline

open Driver (io_bind_ok)
open Driveraux (ToolExit command_exit)

/-- Shared response-file and command tracing options of the three tools. -/
def toolOptions (config : Configuration.Config) (flags : Clflags) : Driveraux.Config :=
  { verbose := flags.option_v
    responseFileStyle := match config.responseFileStyle with
      | .Gnu => .Gnu
      | .Diab => .Diab
      | .Unsupported => .Unsupported }

theorem assemble_exit (input output : String) (flags : Clflags)
    (config : Configuration.Config) {w t}
    (h : Assembler.assemble input output flags config w = .ok () t) :
    ToolExit (toolOptions config flags) none (Assembler.assemble_command config flags input output) 0 := by
  unfold Assembler.assemble at h
  obtain ⟨code, _, hc, h₁⟩ := io_bind_ok h
  by_cases he : code = 0
  · subst code
    exact command_exit _ _ _ hc
  · simp only [bne_iff_ne, he, ne_eq, not_false_eq_true, if_true] at h₁
    obtain ⟨_, _, _, herr⟩ := io_bind_ok h₁
    contradiction

theorem link_exit (exe : String) (files : List String) (flags : Clflags)
    (config : Configuration.Config) {w t}
    (h : Linker.linker exe files flags config w = .ok () t) :
    ToolExit (toolOptions config flags) none (Linker.linker_command config flags exe files) 0 := by
  unfold Linker.linker at h
  obtain ⟨code, _, hc, h₁⟩ := io_bind_ok h
  by_cases he : code = 0
  · subst code
    exact command_exit _ _ _ hc
  · simp only [bne_iff_ne, he, ne_eq, not_false_eq_true, if_true] at h₁
    contradiction

theorem preprocess_exit (input output : String) (state : CommonOptions.State)
    (config : Configuration.Config) {w t}
    (h : Frontend.preprocess input output state config w = .ok () t) :
    ToolExit (toolOptions config state.flags)
      (if output == "-" then none else some (System.FilePath.mk output))
      (Frontend.preprocess_command config state.flags input) 0 := by
  unfold Frontend.preprocess at h
  obtain ⟨_, _, _, h₁⟩ := io_bind_ok h
  obtain ⟨code, _, hc, h₂⟩ := io_bind_ok h₁
  by_cases he : code = 0
  · subst code
    exact command_exit _ _ _ hc
  · simp only [bne_iff_ne, he, ne_eq, not_false_eq_true, if_true] at h₂
    split at h₂
    · obtain ⟨_, _, _, herr⟩ := io_bind_ok h₂
      contradiction
    · contradiction

/-- The linker arguments are resolved in order. Host input paths, flags,
    and generated artifacts flow through the same session. -/
def resolveLinkInputs (s : Session) (files : List Driver.LinkInput) : IO (List String) :=
  files.mapM fun
    | .artifact file => s.artifactPath file
    | .argument text => pure text

/-- A non-interpreting action has this evidence, specific to its operation.
    The world at the end of an action is the one passed to the next. This
    describes observations of host operations, never a semantics of the
    filesystem, toolchain, runtime library or machine. -/
inductive ActionReceipt [ExternalCalls] (s : Session) :
    Driver.PlanAction → Void IO.RealWorld → Void IO.RealWorld → Prop
  | preprocess {name output w u v t path}
      (input : Driveraux.ensure_inputfile_exists name w = .ok () u)
      (resolve : s.artifactPath output u = .ok path v)
      (run : Frontend.preprocess name path s.state.common s.config v = .ok () t)
      (exit : ToolExit (toolOptions s.config s.flags)
        (if path == "-" then none else some (System.FilePath.mk path))
        (Frontend.preprocess_command s.config s.flags name) 0) :
      ActionReceipt s (.preprocess name output) w t
  | compile {name input output w u v t path dest text z tr ds asm cwd sources assembly b}
      (resolveInput : s.artifactPath input w = .ok path u)
      (resolveOutput : s.artifactPath output u = .ok dest v)
      (run : compileCFile s name path dest v = .ok () t)
      (read : readPreprocessed path v = .ok text z)
      (parse : Driver.FrontendHook.run
        { flags := s.options.flags, diagnostics := s.options.diagnostics }
        name text = .ok (tr, ds))
      (outcome : (translationTrace s tr).outcome = .ok asm)
      (simulation : Smallstep.BackwardSimulation (Csem.semantics tr.csyntax)
        (Asm.semantics asm))
      (rendered : Rendered tr.c2cState s.options cwd sources asm assembly)
      (emit : emitAssembly dest assembly b = .ok () t) :
      ActionReceipt s (.compileC name input output) w t
  | assemble {input output w u v t path dest}
      (resolveInput : s.artifactPath input w = .ok path u)
      (resolveOutput : s.artifactPath output u = .ok dest v)
      (run : Assembler.assemble path dest s.flags s.config v = .ok () t)
      (exit : ToolExit (toolOptions s.config s.flags) none
        (Assembler.assemble_command s.config s.flags path dest) 0) :
      ActionReceipt s (.assemble input output) w t
  | link {exe files w u v t names dest}
      (resolve : resolveLinkInputs s files w = .ok names u)
      (resolveOutput : s.artifactPath exe u = .ok dest v)
      (run : Linker.linker dest names s.flags s.config v = .ok () t)
      (exit : ToolExit (toolOptions s.config s.flags) none
        (Linker.linker_command s.config s.flags dest names) 0) :
      ActionReceipt s (.link exe files) w t

/-- A list of receipts retains multiplicity as well as order. -/
inductive PlanReceipt [ExternalCalls] (s : Session) :
    List Driver.PlanAction → Void IO.RealWorld → Void IO.RealWorld → Prop
  | done (w) : PlanReceipt s [] w w
  | next {action rest w u t}
      (actionRun : runAction s action w = .ok none u)
      (receipt : ActionReceipt s action w u)
      (tail : PlanReceipt s rest u t) : PlanReceipt s (action :: rest) w t

theorem action_receipt [ExternalCalls] (s : Session) (hf : s.frontEnd = defaultFrontEnd)
    (action : Driver.PlanAction) (normal : ∀ name input, action ≠ .interpret name input)
    {w t} (h : runAction s action w = .ok none t) :
    ActionReceipt s action w t := by
  cases action with
  | interpret name input => exact False.elim (normal _ _ rfl)
  | compileC name input output =>
    obtain ⟨path, dest, _, _, hi, ho, hfile⟩ := runAction_compileC s name input output h
    obtain ⟨_, _, _, _, _, _, _, _, _, hread, hparse, _, hout, hsim, hr, he⟩ :=
      compileCFile_correct s hf name path dest hfile
    exact .compile hi ho hfile hread hparse hout hsim hr he
  | preprocess name output =>
    rw [runAction] at h
    obtain ⟨⟨⟩, _, hi, h₁⟩ := io_bind_ok h
    obtain ⟨path, _, ho, h₂⟩ := io_bind_ok h₁
    obtain ⟨⟨⟩, _, hr, h₃⟩ := io_bind_ok h₂
    cases h₃
    exact .preprocess hi ho hr (preprocess_exit _ _ _ _ hr)
  | assemble input output =>
    rw [runAction] at h
    obtain ⟨path, _, hi, h₁⟩ := io_bind_ok h
    obtain ⟨dest, _, ho, h₂⟩ := io_bind_ok h₁
    obtain ⟨⟨⟩, _, hr, h₃⟩ := io_bind_ok h₂
    cases h₃
    exact .assemble hi ho hr (assemble_exit _ _ _ _ hr)
  | link exe files =>
    rw [runAction] at h
    obtain ⟨names, _, hi, h₁⟩ := io_bind_ok h
    obtain ⟨dest, _, ho, h₂⟩ := io_bind_ok h₁
    obtain ⟨⟨⟩, _, hr, h₃⟩ := io_bind_ok h₂
    cases h₃
    exact .link hi ho hr (link_exit _ _ _ _ hr)

theorem ActionsRun.receipt [ExternalCalls] {s : Session} (hf : s.frontEnd = defaultFrontEnd)
    {actions : List Driver.PlanAction} {w status t}
    (run : ActionsRun s actions w status t)
    (normal : ∀ name input, Driver.PlanAction.interpret name input ∉ actions) :
    PlanReceipt s actions w t := by
  induction run with
  | done => exact .done _
  | next first _ ih =>
    refine .next first (action_receipt s hf _ ?_ first) (ih ?_)
    · rintro n i rfl
      exact normal n i List.mem_cons_self
    · exact fun n i h => normal n i (List.mem_cons_of_mem _ h)
  | early first =>
    obtain ⟨name, input, rfl⟩ := early_interpret s _ first
    exact False.elim (normal name input List.mem_cons_self)

end LCC.Pipeline
