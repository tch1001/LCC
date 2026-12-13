/- Compose the pure LCC compilation path, ELF checker and byte execution
   for a closed constant-return main. -/
import LCC.X86.Binary.Pipeline
import LCC.X86.Binary.Run

namespace LCC.Binary
open Machine

/-- Candidate from the expanded main. A candidate alone is insufficient.
    The whole shape and both artifacts are checked below. -/
def mainLiteral (fn : Asm.Function) : Option LCC.Int32 :=
  match (fn.fn_code[(4 : Nat)]? : Option Asm.Instruction) with
  | some (.Pmovl_ri .RAX n) => some n
  | _ => none

def checkedConstant (name : Ident → String) (p : Asm.program)
    (obj exe : ByteArray) : Option LCC.Int32 :=
  match PTree.get p.prog_main (prog_defmap p) with
  | some (.Gfun (.Internal fn)) => do
    let n ← mainLiteral fn
    if fn.fn_code = constantMain n ∧ validate name p obj exe = true then some n else none
  | _ => none

/-- A concrete file-backed execution under arbitrary layout and entry
    registers, using the modeled memory with an installed return slot. -/
def Returns (exe : ByteArray) (s : Elf.Symbol) (n : LCC.Int32) : Prop :=
  ∀ (bias sp ra a : Nat), bias+s.addr+s.size ≤ 2^64 → 8 ≤ sp → sp+8 < 2^64 →
    ra < 2^64 → Apart (sp-8) 16 (bias+s.addr) s.size →
    let m := image exe s bias sp ra
    run 6 ⟨bias+s.addr,sp,a,m⟩ = some ⟨ra,sp+8,n.toNat,store m (sp-8) (sp+8)⟩

theorem checkedConstant_sound {name p obj exe n}
    (h : checkedConstant name p obj exe = some n) :
    Valid name p obj exe ∧ ∃ s, Located ⟨name,p,obj,exe⟩ p.prog_main s ∧
      Returns exe s.exe n := by
  unfold checkedConstant at h
  split at h
  next fn he =>
    obtain ⟨v,_,hv⟩ := Option.bind_eq_some_iff.mp h
    split at hv
    next hc =>
      cases hv
      obtain ⟨b,hs,hf⟩ := (Genv.find_def_symbol p).mp he
      obtain ⟨s,hl,_,_,_,hr⟩ := validated_return hc.2 hs (Genv.find_funct_ptr_iff.mpr hf) hc.1
      exact ⟨validate_sound hc.2,s,hl,fun bias sp ra a hc lo hi ha sep =>
        hr bias sp ra _ a (image_entry hc lo hi ha sep)⟩
    next => contradiction
  next => contradiction

def compileConstant (c : Csyntax.program) (atoms : Atoms.Table) (opts : Pipeline.Options)
    (decl : C2C.AtomTable) (obj exe : ByteArray) : Option LCC.Int32 :=
  match expanded (Pipeline.compile_csyntaxTrace c atoms opts decl).outcome atoms opts with
  | .error _ => none
  | .ok p => checkedConstant (names atoms) p obj exe

/-- No hypotheses about a particular assembler, linker, or expected exit
    code. This relates the actual compiler result to the loaded function
    under projected execution, without identifying the CRT entry with main. -/
theorem compileConstant_sound {c atoms opts decl obj exe n}
    (h : compileConstant c atoms opts decl obj exe = some n) :
    ∃ p s, Pipeline.compile_csyntax c atoms opts decl =
        .ok (PrintAsm.renderProgram (Pipeline.printerConfig
          (Pipeline.withExpanderAtoms atoms) opts decl) p) ∧
      Valid (names atoms) p obj exe ∧
      Located ⟨names atoms,p,obj,exe⟩ p.prog_main s ∧ Returns exe s.exe n := by
  unfold compileConstant at h
  split at h
  · contradiction
  next p he =>
    obtain ⟨hv,s,hl,hr⟩ := checkedConstant_sound h
    exact ⟨p,s,expanded_rendered decl he,hv,hl,hr⟩

end LCC.Binary
