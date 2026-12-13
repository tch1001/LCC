/-
  Link the front-end observation to byte execution for the constant-return
  frame. Neither the instruction literal nor an exit status is supplied by
  the caller. The equality of the byte result and the source result is
  derived from the expanded machine's semantics.
-/
import LCC.Driver.Integration.Artifacts
import LCC.X86.AsmexpandProof.ConstantMain
import LCC.X86.AsmexpandProof.Behavior
import LCC.X86.Binary.Constant
import LCC.Backend.PrintAsmProof

namespace LCC.Integration

open Cparser

private theorem target_terminates {p : Asm.program} {s : Asm.State}
    {n : Int32} {fuel : Nat} (h : AsmexpandProof.targetRun p fuel s = some n) :
    StateBehaves (AsmexpandProof.semantics p) s (.Terminates E0 n) := by
  obtain ⟨sf, hs, hf⟩ := AsmexpandProof.targetRun_sound h
  exact .state_terminates _ sf _ hs hf

/-- Read the literal out of an instruction pattern without ever comparing
    it to the separately computed source observation. -/
def Output.leaf (o : Output) : Bool :=
  match PTree.get o.program.prog_main (prog_defmap o.program) with
  | some (.Gfun (.Internal fn)) =>
    match Binary.mainLiteral fn with
    | some n => decide (fn.fn_code = Binary.constantMain n)
    | none => false
  | _ => false

def Output.printer (o : Output) (opts : Pipeline.Options) : PrintAsmaux.Config :=
  Pipeline.printerConfig (Pipeline.withExpanderAtoms o.trees.tr.c2cState.atoms) opts
    o.trees.tr.c2cState.decl_atom

/-- Require actual source-to-file validation, printer readback and the
    supported entry code. There is no dynamic machine execution here. -/
def checkLeaf (opts : Pipeline.Options) (fuel : Nat) (env : Preprocess.Env)
    (name source : String) (obj exe : ByteArray) : Option Output := do
  let o ← checkFiles opts fuel env name source obj exe
  if o.leaf && PrintAsmProof.check (o.printer opts) o.program (o.assembly opts)
    then some o else none

variable {opts : Pipeline.Options} {fuel : Nat} {env : Preprocess.Env}
  {name source : String} {obj exe : ByteArray} {o : Output}

private theorem literal_eq [ExternalCalls] {n : Int32} {b : Block} {fn : Asm.Function}
    (v : TypedResult o.trees o.result o.program)
    (hs : Genv.find_symbol (Genv.globalenv o.program) o.program.prog_main = some b)
    (hf : Genv.find_funct_ptr (Genv.globalenv o.program) b = some (.Internal fn))
    (hc : fn.fn_code = Binary.constantMain n) :
    n = o.result := by
  have hex := (v.expanded _).mpr rfl
  obtain ⟨m, hm⟩ : ∃ m, Genv.init_mem o.program = some m := by
    cases hex with
    | program_runs st _ hi _ =>
      change AsmexpandProof.start o.program = some st at hi
      obtain ⟨m, hm, _⟩ := Option.bind_eq_some_iff.mp hi
      exact ⟨m, hm⟩
  have code : fn.fn_code = AsmexpandProof.constantMain n := hc
  obtain ⟨s, hstart, hrun⟩ := AsmexpandProof.constant_main_target hm hs hf code
  have eq := (v.expanded (.Terminates E0 n)).mp
    (.program_runs _ _ (by exact hstart) (target_terminates hrun))
  exact (ProgramBehavior.Terminates.inj eq).2

/-- Exact projected effect at main, for any compatible initial memory and
    arbitrary incoming accumulator. Six byte instructions execute because
    the seventh expanded instruction is a CFI directive. -/
def ByteExecution (o : Output) (obj exe : ByteArray) : Prop :=
  ∃ s, Binary.Located ⟨o.names, o.program, obj, exe⟩ o.program.prog_main s ∧
    Binary.Elf.Relocations obj s.obj [] ∧
    s.obj.bytes obj = Binary.leafBytes o.result ∧
    s.exe.bytes exe = Binary.leafBytes o.result ∧
    ∀ bias sp ra mem a, Binary.Machine.Entry exe s.exe bias sp ra mem →
      Binary.Machine.run 6 ⟨bias + s.exe.addr, sp, a, mem⟩ =
        some ⟨ra, sp + 8, o.result.toNat, Binary.Machine.store mem (sp - 8) (sp + 8)⟩

theorem Output.leaf_executes [ExternalCalls] (o : Output)
    (v : TypedResult o.trees o.result o.program) (hleaf : o.leaf = true)
    (files : Binary.validate o.names o.program obj exe = true) :
    ByteExecution o obj exe := by
  unfold Output.leaf at hleaf
  split at hleaf <;> try contradiction
  rename_i fn hfind
  split at hleaf <;> try contradiction
  rename_i n _
  have hc : fn.fn_code = Binary.constantMain n := of_decide_eq_true hleaf
  obtain ⟨b, hs, hf⟩ := (Genv.find_def_symbol o.program).mp hfind
  have hfun := Genv.find_funct_ptr_iff.mpr hf
  rw [literal_eq (o := o) v hs hfun hc] at hc
  exact Binary.Machine.validated_return files hs hfun hc

theorem checkLeaf_sound [ExternalCalls]
    (h : checkLeaf opts fuel env name source obj exe = some o) :
    Verified opts env name source o obj exe ∧
    PrintAsmProof.decode (o.printer opts) (PrintAsmProof.guide o.program) (o.assembly opts) =
      some o.program ∧ ByteExecution o obj exe := by
  obtain ⟨x, hfiles, hx⟩ := Option.bind_eq_some_iff.mp h
  split at hx <;> try contradiction
  rename_i hboth
  cases hx
  obtain ⟨hleaf, htext⟩ := Bool.and_eq_true_iff.mp hboth
  have v := checkFiles_sound hfiles
  exact ⟨v, PrintAsmProof.check_sound htext,
    o.leaf_executes v.behaviors hleaf (checkFiles_iff.mp hfiles).2⟩

/-- A valid file cannot make the entry contract vacuous. For any caller's
    64-bit return address, construct an aligned, disjoint stack and an
    actual byte memory at zero load bias. Every accumulator value works. -/
theorem ByteExecution.runs (h : ByteExecution o obj exe)
    (ra : Nat) (hra : ra < 2^64) :
    ∃ s sp m, Binary.Located ⟨o.names, o.program, obj, exe⟩ o.program.prog_main s ∧
      sp % 16 = 8 ∧ Binary.Machine.Entry exe s.exe 0 sp ra m ∧
      ∀ a, Binary.Machine.run 6 ⟨s.exe.addr, sp, a, m⟩ =
        some ⟨ra, sp + 8, o.result.toNat, Binary.Machine.store m (sp - 8) (sp + 8)⟩ := by
  obtain ⟨s, hl, _, _, he, run⟩ := h
  have size := congrArg List.length he
  simp only [Binary.Elf.Symbol.bytes, Binary.slice_length, Binary.leafBytes_length] at size
  have range : 0 + s.exe.addr + s.exe.size ≤ 2^64 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bound, hi, _⟩ := hl.2.2.1
    rw [Nat.zero_add]; exact Nat.le_trans bound hi
  let sp := if s.exe.addr < 65536 then 131080 else 32776
  have layout : sp % 16 = 8 ∧ 8 ≤ sp ∧ sp + 8 < 2^64 ∧
      Binary.Apart (sp - 8) 16 (0 + s.exe.addr) s.exe.size := by
    unfold sp Binary.Apart
    split <;> omega
  have entry := Binary.Machine.image_entry (exe := exe) range
    layout.2.1 layout.2.2.1 hra layout.2.2.2
  exact ⟨s, sp, _, hl, layout.1, entry,
    fun a => by simpa only [Nat.zero_add] using run 0 sp ra _ a entry⟩

theorem checkLeaf_runs [ExternalCalls]
    (h : checkLeaf opts fuel env name source obj exe = some o)
    (ra : Nat) (hra : ra < 2^64) :
    ∃ r s sp m, observe env name source = some r ∧
      Binary.Located ⟨o.names, o.program, obj, exe⟩ o.program.prog_main s ∧
      sp % 16 = 8 ∧ Binary.Machine.Entry exe s.exe 0 sp ra m ∧
      ∀ a, Binary.Machine.run 6 ⟨s.exe.addr, sp, a, m⟩ =
        some ⟨ra, sp + 8, r.toNat, Binary.Machine.store m (sp - 8) (sp + 8)⟩ := by
  obtain ⟨v, _, bytes⟩ := checkLeaf_sound h
  obtain ⟨s, sp, m, run⟩ := bytes.runs ra hra
  exact ⟨o.result, s, sp, m, v.observation, run⟩

end LCC.Integration
