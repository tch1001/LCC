/- Cminor integer results in XLEN-bit machine registers. -/
import LCC.RISCV.Machine
import LCC.RISCV.SplitCall

namespace LCC.RISCV.Physical

variable [ExternalCalls]

theorem emitLeaf_call {t : Model} {name text : String} {f : Cminor.Function}
    (printed : emitLeaf t name f = some text)
    {rs : Regs} {hw : Bank t} (initial : agree t rs hw)
    {vs : List Val} (args : Incoming rs (loc_arguments t f.fn_sig) vs)
    {ge : Cminor.genv} {m m' : Mem} {tr : Trace} {v : Val}
    (call : Cminor.EvalFuncall ge m (.Internal f) vs tr m' v) :
    ∃ code, compileLeaf t f = some code ∧ emitBlock t name code = some text ∧
      tr = E0 ∧ Represents t (run t code hw (.arg 0)) (Datum.project v) := by
  obtain ⟨code, gen, output, ht, val⟩ := RISCV.emitLeaf_call printed args call
  refine ⟨code, gen, output, ht, ?_⟩
  rw [← val]
  have eq (v : Datum) : Datum.project v.toVal = v := by cases v <;> rfl
  rw [eq]
  exact run_correct output initial _

/-- No input registers are assumed for a compiled main function. -/
theorem compileEntry_terminates {t : Model} {p : Cminor.program} {code : Code}
    (gen : compileEntry t p = some code) {name text : String}
    (printed : emitBlock t name code = some text) {tr : Trace} {result : Int32}
    (term : Cminor.BigstepProgramTerminates p tr result) (hw : Bank t) :
    tr = E0 ∧ run t code hw (.arg 0) = result.signExtend t.xlen := by
  obtain ⟨ht, val⟩ := RISCV.compileEntry_terminates gen term (fun _ => .undef)
  have initial : agree t (fun _ => .undef) hw := fun _ => True.intro
  have h := run_correct printed initial (.arg 0)
  rw [val] at h
  exact ⟨ht, h⟩

open SplitLong

def readPair (hw : Bank .rv32) (i : Arg) := I64.ofwords (hw (hi i)) (hw (lo i))

omit [ExternalCalls] in
private theorem read_word {x : Bits .rv32} {n : Int32}
    (h : Represents .rv32 x (.word n)) : x = n := by
  change x = n.signExtend 32 at h
  rwa [BitVec.signExtend_eq] at h

def initialWords (hw : Bank .rv32) : Regs := fun r => .word (hw r)

omit [ExternalCalls] in
theorem readPair_incoming (hw : Bank .rv32) :
    SplitLong.Incoming (initialWords hw) (readPair hw) := by
  intro i
  simp [holds, readPair, initialWords, I64.lo_ofwords, I64.hi_ofwords]

omit [ExternalCalls] in
theorem readPair_result {hw : Bank .rv32} {code : Code} {name text : String} {n : Int64}
    (printed : emitBlock .rv32 name code = some text)
    (result : holds (RISCV.run code (initialWords hw)) (.arg 0) (.arg 1) n) :
    readPair (run .rv32 code hw) 0 = n := by
  obtain ⟨low, high⟩ := result
  have initial : agree .rv32 (initialWords hw) hw := by
    intro r
    change hw r = (hw r).signExtend 32
    exact (BitVec.signExtend_eq _).symm
  have l := run_correct printed initial (.arg 0)
  have h := run_correct printed initial (.arg 1)
  rw [low] at l
  rw [high] at h
  change I64.ofwords (run .rv32 code hw (.arg 1)) (run .rv32 code hw (.arg 0)) = n
  rw [read_word l, read_word h, I64.ofwords_recompose]

/-- RV32 arguments are read from ABI pairs and the result is reassembled
    from the actual final a0 and a1 bits. -/
theorem split_call {f : Cminor.Function} {code : Code}
    (gen : SplitLong.compileFunction f = some code) {name text : String}
    (printed : emitBlock .rv32 name code = some text)
    {hw : Bank .rv32} {vs : List Val}
    (actual : Arguments (readPair hw) (loc_arguments .rv32 f.fn_sig) vs)
    {ge : Cminor.genv} {m m' : Mem} {tr : Trace} {v : Val}
    (call : Cminor.EvalFuncall ge m (.Internal f) vs tr m' v) :
    tr = E0 ∧ v = .Vlong (readPair (run .rv32 code hw) 0) := by
  obtain ⟨ht, n, rfl, result⟩ :=
    SplitLong.compileFunction_call gen (readPair_incoming hw) actual call
  exact ⟨ht, congrArg Val.Vlong (readPair_result printed result).symm⟩

end LCC.RISCV.Physical
