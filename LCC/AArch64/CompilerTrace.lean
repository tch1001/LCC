/- The verified compiler with the intermediate programs that the driver of
   CompCert can write to files: the calls of `print` in driver/Compiler.v
   (-dclight, -dcminor, -drtl, -dltl, -dmach). The passes are those of
   Compiler.lean in the same order; what is added is a record of the program
   at each of the 13 places. `transf_c_program_outcome` says that the result
   is that of the verified compiler. The record of a run that fails holds
   the programs before the failure, as the files of CompCert do. -/
import LCC.AArch64.Compiler
import LCC.AArch64.PrintClight
import LCC.AArch64.PrintRTL
import LCC.AArch64.PrintLTL
import LCC.AArch64.PrintMach
import LCC.Backend.PrintCminor

namespace LCC.AArch64.CompilerTrace
open Target

/-- A program at a place where `Compiler.v` calls a printer. The number of
    an RTL program is that of `print_RTL`. -/
inductive Event where
  | clight (p : Clight.program)
  | cminor (p : Cminor.program)
  | rtl (pass : Nat) (p : RTL.program)
  | ltl (p : LTL.program)
  | mach (p : Mach.program)

/-- A result with the programs recorded before it. -/
structure Run (A : Type) where
  events : List Event
  outcome : Res A

namespace Run

instance : Monad Run where
  pure a := ⟨[], .ok a⟩
  bind r f := match r.outcome with
    | .error m => ⟨r.events, .error m⟩
    | .ok a => ⟨r.events ++ (f a).events, (f a).outcome⟩

/-- A pass. -/
def ofRes {A : Type} (r : Res A) : Run A := ⟨[], r⟩

/-- A call of a printer. -/
def emit (e : Event) : Run Unit := ⟨[e], .ok ()⟩

@[simp] theorem outcome_ofRes {A : Type} (r : Res A) : (ofRes r).outcome = r := rfl

@[simp] theorem outcome_emit (e : Event) : (emit e).outcome = .ok () := rfl

@[simp] theorem outcome_pure {A : Type} (a : A) : (pure a : Run A).outcome = .ok a := rfl

@[simp] theorem outcome_bind {A B : Type} (r : Run A) (f : A → Run B) :
    (r >>= f).outcome = r.outcome.bind fun a => (f a).outcome := by
  obtain ⟨events, outcome⟩ := r
  cases outcome <;> rfl

end Run

private theorem bind_bind {A B C : Type} (x : Res A) (f : A → Res B) (g : B → Res C) :
    (x.bind f).bind g = x.bind fun a => (f a).bind g := by
  cases x <;> rfl

private theorem ok_bind {A B : Type} (a : A) (f : A → Res B) : (Res.ok a).bind f = f a := rfl

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- `Compiler.transf_c_program` with the calls of `print`. -/
def transf_c_program (syms : Asmgen.Symbols) (p : Csyntax.program) : Run Asm.Program := do
  let p ← Run.ofRes (SimplExpr.transl_program p)
  Run.emit (.clight p)
  let p ← Run.ofRes (SimplLocals.transf_program p)
  let p ← Run.ofRes (Cshmgen.transl_program p)
  let p ← Run.ofRes (Cminorgen.transl_program p)
  Run.emit (.cminor p)
  let p ← Run.ofRes (CminorBackend.select syms p)
  let p ← Run.ofRes (RTLgen.transl_program p)
  Run.emit (.rtl 0 p)
  let p ← Run.ofRes (passIf (optim_tailcalls ()) (total Tailcall.transf_program) p)
  Run.emit (.rtl 1 p)
  let p ← Run.ofRes (Inlining.transf_program p)
  Run.emit (.rtl 2 p)
  let p ← Run.ofRes (total Renumber.transf_program p)
  Run.emit (.rtl 3 p)
  let p ← Run.ofRes (passIf (optim_constprop ()) (total (OptBackend.propagate syms)) p)
  Run.emit (.rtl 4 p)
  let p ← Run.ofRes (passIf (optim_constprop ()) (total Renumber.transf_program) p)
  Run.emit (.rtl 5 p)
  let p ← Run.ofRes (passIf (optim_CSE ()) CSE.transf_program p)
  Run.emit (.rtl 6 p)
  let p ← Run.ofRes (passIf (optim_redundancy ()) Deadcode.transf_program p)
  Run.emit (.rtl 7 p)
  let p ← Run.ofRes (Unusedglob.transform_program p)
  Run.emit (.rtl 8 p)
  let p ← Run.ofRes (Allocation.transf_program p)
  Run.emit (.ltl p)
  let p ← Run.ofRes (LtlBackend.lower p)
  let p ← Run.ofRes (Stacking.transf_program (abi := ⟨abi.kind⟩) p)
  Run.emit (.mach p)
  Run.ofRes (Asmgen.transf_program syms p)

/-- Without the record, the run is the verified compiler. -/
theorem transf_c_program_outcome (syms : Asmgen.Symbols) (p : Csyntax.program) :
    (transf_c_program syms p).outcome = Compiler.transf_c_program syms p := by
  simp only [transf_c_program, Compiler.transf_c_program, Compiler.lower, Compiler.frontEnd,
    CminorBackend.lower, SelBackend.lower, OptBackend.lower, OptBackend.optimize,
    RtlBackend.lower, Run.outcome_bind, Run.outcome_ofRes, Run.outcome_emit, bind_bind,
    ok_bind]
  rfl

/-! ## The text of the files -/

/-- What the printers ask about identifiers: the tables of the unit. -/
structure Names where
  atom : Ident → String
  temp : Ident → String
  static : Ident → Bool
  literal : Ident → PrintCsyntax.LiteralKind

/-- The suffix of the file after the name of the source, and its text. -/
def Event.render (n : Names) : Event → String × String
  | .clight p => (".light.c", PrintClight.print_program_with
      { atom := n.atom, temp := n.temp, atom_is_static := n.static, atom_literal := n.literal }
      .Clight1 p)
  | .cminor p => (".cm", LCC.PrintCminor.print_program n.atom p)
  | .rtl pass p => (s!".rtl.{pass}", PrintRTL.print_program n.atom p)
  | .ltl p => (".ltl", PrintLTL.print_program n.atom p)
  | .mach p => (".mach", PrintMach.print_program n.atom p)

/-- The option that asks for the file. -/
def Event.wanted (flags : Clflags) : Event → Bool
  | .clight _ => flags.option_dclight
  | .cminor _ => flags.option_dcminor
  | .rtl _ _ => flags.option_drtl
  | .ltl _ => flags.option_dltl
  | .mach _ => flags.option_dmach

end LCC.AArch64.CompilerTrace
