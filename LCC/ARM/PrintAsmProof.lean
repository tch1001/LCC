/- Verified properties of the experimental ARM assembly emitter.
   External assembly and linking remain outside the proof boundary. -/
import LCC.ARM.PrintAsm
import LCC.ARM.ForwardSimulation

namespace LCC.ARM.TargetPrinter
open Asm Preg

/-- The pair of conditional instructions used for select has complementary
    predicates when the condition bits hold actual hardware flags. -/
theorem inverse_correct (c : Testcond) (rs : Regset) (n z k v : Bool) :
    let flags := set_flags rs (Val.of_bool n) (Val.of_bool z) (Val.of_bool k) (Val.of_bool v)
    eval_testcond (inverse c) flags = (eval_testcond c flags).map Bool.not := by
  cases c <;> cases n <;> cases z <;> cases k <;> cases v <;> rfl

theorem setsFlags_undefined {cfg : Config} {ge : Symbols} {vp : ValidPtr} {i : Instruction} {rs rs' : Regset}
    (h : setsFlags i = true) (e : exec_data cfg ge vp i rs = some rs') (b : Crbit) : rs' (CR b) = Vundef := by
  cases i
  all_goals first
    | (cases h; done)
    | (cases e; cases b <;> rfl)
    | (rename_i a; cases a <;> first | (cases h; done) | (cases e; cases b <;> rfl))

/-- The two arguments printed for a .word directive have exactly the
    same memory image as a single 64-bit target constant. This result
    concerns operand selection, before external parsing of decimal text. -/
theorem words64_image (cfg : Config) (x : Int64) :
    ∃ a b : Int32, words64 cfg.big_endian x = line ".word" [toString a.toNat,toString b.toNat] ∧
      cfg.target.encode_int 4 (I32.unsigned a) ++ cfg.target.encode_int 4 (I32.unsigned b) =
      cfg.target.encode_int 8 (I64.unsigned x) := by
  refine ⟨if cfg.big_endian then I64.hiword x else I64.loword x,
    if cfg.big_endian then I64.loword x else I64.hiword x,?_,?_⟩
  · cases cfg.big_endian <;> rfl
  · unfold Target.encode_int Target.rev_if_be
    rw [bytes_of_int64,cfg.endian]
    cases cfg.big_endian <;> simp

theorem printProgram_inv {cfg : Config} {names : Names} {p : Asm.Program}
    {place : Ident → Placement} {text : String} (h : printProgram cfg names p place = .ok text) :
    ∃ parts, text = prologue cfg ++ String.join parts ++
      line ".section" [".note.GNU-stack","\"\"","%progbits"] ∧
      ListForall2 (fun g s => printDefinition cfg names p.prog_public place g = .ok s)
        p.prog_defs parts := by
  unfold printProgram at h
  split at h
  · cases h
  · obtain ⟨parts,hp,he⟩ := Res.bind_inversion h
    cases he
    exact ⟨parts,rfl,Res.mmap_inversion _ hp⟩

/-- Successful emission identifies an intermediate pre-expansion
    program with the established Mach simulation, and the precise
    expansion/printing results that still require semantic validation. -/
theorem emitMach_boundary {cfg : Config} {names : Names} {p : Mach.Program} {text : String}
    (h : emitMach cfg names p = .ok text) {ext : ExternalCall}
    (compat : Asmgen.ExternalCompatible ext) :
    ∃ asm expanded,
      Smallstep.ForwardSimulation (Mach.semantics cfg ext p) (Asm.semantics cfg ext asm) ∧
      Asmgen.transf_program cfg p = .ok asm ∧
      Asmexpand.expand_program cfg asm = .ok expanded ∧
      expanded.prog_main = p.prog_main ∧ expanded.prog_public = p.prog_public ∧
      printProgram cfg names expanded = .ok text := by
  obtain ⟨asm,expanded,ha,he,hp⟩ := emitMach_inv h
  have a := Asmgen.transf_program_inv ha
  have e := Asmexpand.expand_program_inv he
  exact ⟨asm,expanded,Asmgen.transf_program_correct ha compat,ha,he,
    e.1.trans a.1,e.2.1.trans a.2.1,hp⟩

end LCC.ARM.TargetPrinter
