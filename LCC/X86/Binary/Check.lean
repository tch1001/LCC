/- Opt-in gate from preprocessed input and two files, following the
   default non-debug LCC pipeline, including pragma-reserved registers. -/
import LCC.X86.Binary.Constant
import LCC.X86.Binary.PairImage

namespace LCC.Binary
open Machine

inductive Scope where
  | functions
  | constant (value : LCC.Int32)
  | call (value : LCC.Int32)
deriving DecidableEq, Repr

/-- An execution claim always includes the loaded main symbol. A structural
    receipt instead identifies the validated main body. -/
def Evidence (u : Input) : Scope → Prop
  | .functions =>
    ∃ s, Located u u.program.prog_main s ∧ ∃ fn : Asm.Function,
      (u.program.prog_main, Globdef.Gfun (.Internal fn)) ∈ u.program.prog_defs ∧
        Body u s fn.fn_code
  | .constant n =>
    ∃ s, Located u u.program.prog_main s ∧ Returns u.exe s.exe n
  | .call n =>
    ∃ s t d id sg, Located u u.program.prog_main s ∧
      CallSite u s t enterCode id sg 13 d ∧ PairReturns u.exe s.exe t.exe n ∧
      ∀ bias sp ra m a, CallerEntry u.exe s.exe t.exe bias sp ra m →
        run 13 ⟨bias+s.exe.addr,sp,a,m⟩ =
          some ⟨ra,sp+8,n.toNat,afterCall m sp (bias+s.exe.addr+18)⟩

private def internalAt (p : Asm.program) (id : Ident) :
    Option {fn : Asm.Function // (id, Globdef.Gfun (.Internal fn)) ∈ p.prog_defs} :=
  match h : PTree.get id (prog_defmap p) with
  | some (.Gfun (.Internal fn)) => some ⟨fn,in_prog_defmap h⟩
  | _ => none

private def calling (u : Input) (ok : validate u.name u.program u.obj u.exe = true) :
    Option {r // Evidence u r} := do
  let ⟨main,hm⟩ ← internalAt u.program u.program.prog_main
  let some (.Pcall_s id sg) := (main.fn_code[(4 : Nat)]? : Option Asm.Instruction) | none
  let ⟨leaf,hl⟩ ← internalAt u.program id
  let n ← mainLiteral leaf
  if h : main.fn_code = callerCode id sg ∧ leaf.fn_code = constantMain n ∧ u.program.prog_main ≠ id then
    some ⟨.call (I32.add n 1), by
      obtain ⟨s,t,d,hs,site,hr⟩ := validated_caller ok hm h.1 hl h.2.1
      have sep := ((validate_sound ok).separated hs site.target h.2.2).2.2
      exact ⟨s,t,d,id,sg,hs,site,fun bias sp ra a hc ht lo hi ha sc st =>
        hr bias sp ra _ a (pairImage_entry sep hc ht lo hi ha sc st),hr⟩⟩
  else none

private def classify (u : Input) (ok : validate u.name u.program u.obj u.exe = true) :
    {r // Evidence u r} :=
  match h : checkedConstant u.name u.program u.obj u.exe with
  | some n => ⟨.constant n,(checkedConstant_sound h).2⟩
  | none =>
    match calling u ok with
    | some r => r
    | none => ⟨.functions,by
        obtain ⟨fn,s,hd,hl,hb⟩ := (validate_sound ok).main
        exact ⟨s,hl,fn,hd,hb⟩⟩

inductive Failure where
  | frontend | backend | unsupportedOrMismatch
deriving Repr, DecidableEq

def traceResult (t : Driver.FrontendHook.Translation) : Res Asm.program :=
  (Pipeline.compile_csyntaxTrace t.csyntax t.c2cState.atoms {} t.c2cState.decl_atom
    { reserved_registers := t.c2cState.pragmaMetadata.reserved_registers }).outcome

/-- The IO wrapper supplies the three untrusted inputs. No executable
    is invoked and no external disassembly or symbol manifest is read. -/
def checkSource (path text : String) (obj exe : ByteArray) : Except Failure Scope :=
  match Driver.FrontendHook.run {} path text with
  | .error _ => .error .frontend
  | .ok (t,_) =>
    match expanded (traceResult t) t.c2cState.atoms {} with
    | .error _ => .error .backend
    | .ok p =>
      let name := names t.c2cState.atoms
      if h : validate name p obj exe = true then
        .ok (classify ⟨name,p,obj,exe⟩ h).val
      else .error .unsupportedOrMismatch

/-- Characterization of a successful command result in terms of the actual
    pure LCC functions, contents of both files, and the scope-specific
    evidence. This is a computation path, not C text semantics. -/
theorem checkSource_sound {path text obj exe scope}
    (h : checkSource path text obj exe = .ok scope) :
    ∃ t ds p, Driver.FrontendHook.run {} path text = .ok (t,ds) ∧
      expanded (traceResult t) t.c2cState.atoms {} = .ok p ∧
      Pipeline.finish_csyntax (traceResult t) t.c2cState.atoms {} t.c2cState.decl_atom =
        .ok (PrintAsm.renderProgram (Pipeline.printerConfig
          (Pipeline.withExpanderAtoms t.c2cState.atoms) {} t.c2cState.decl_atom) p) ∧
      Valid (names t.c2cState.atoms) p obj exe ∧
      Evidence ⟨names t.c2cState.atoms,p,obj,exe⟩ scope := by
  unfold checkSource at h
  split at h
  · contradiction
  next t ds ht =>
    split at h
    · contradiction
    next p he =>
      dsimp only at h
      split at h
      next ok =>
        cases h
        exact ⟨t,ds,p,ht,he,expanded_rendered _ he,validate_sound ok,
          (classify ⟨_,p,obj,exe⟩ ok).property⟩
      next => contradiction

end LCC.Binary
