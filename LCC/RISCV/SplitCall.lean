/- RV32 ILP32D calls returning a split long long. -/
import LCC.RISCV.SplitSelection
import LCC.RISCV.Homogeneous

namespace LCC.RISCV.SplitLong

def pairLocation (i : Arg) : Rpair ArgLoc :=
  .Twolong (.reg (hi i).mreg) (.reg (lo i).mreg)

def pairIndex (p : Rpair ArgLoc) : Option Arg :=
  (List.finRange 4).find? (fun i => pairLocation i == p)

theorem pairIndex_location (i : Arg) : pairIndex (pairLocation i) = some i := by
  revert i
  decide +kernel

def compileFunction := Homogeneous.compileFunction .rv32 .Xlong pairIndex compileCminor

abbrev Arguments (args : Arg → Int64) :=
  Homogeneous.Arguments pairLocation (fun i => .Vlong (args i))

/-- All four RV32 input pairs carry concrete bits. Only the pairs found
    by loc_arguments are associated with Cminor argument values. -/
theorem compileFunction_call [ExternalCalls] {f : Cminor.Function} {code : Code}
    (gen : compileFunction f = some code)
    {rs : Regs} {args : Arg → Int64} (incoming : Incoming rs args)
    {vs : List Val} (actual : Arguments args (loc_arguments .rv32 f.fn_sig) vs)
    {ge : Cminor.genv} {m m' : Mem} {tr : Trace} {v : Val}
    (call : Cminor.EvalFuncall ge m (.Internal f) vs tr m' v) :
    tr = E0 ∧ ∃ n, v = .Vlong n ∧ holds (run code rs) (.arg 0) (.arg 1) n := by
  obtain ⟨ht, _, _, _, _, _, agree, compiled, ev⟩ :=
    Homogeneous.compiled_call pairIndex_location gen actual call
  exact ⟨ht, compileCminor_correct (args := args) agree incoming compiled ev⟩

end LCC.RISCV.SplitLong
