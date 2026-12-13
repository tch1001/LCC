/- RV32 and RV64 hard-float calls over single or double arithmetic. -/
import LCC.RISCV.FloatSelection
import LCC.RISCV.Homogeneous

namespace LCC.RISCV.FP

def location (i : Index) : Rpair ArgLoc := .One (.reg (argument i))

def argIndex (a : Rpair ArgLoc) : Option Index :=
  (List.finRange 8).find? (fun i => location i == a)

theorem argIndex_location (i : Index) : argIndex (location i) = some i := by
  revert i
  decide +kernel

def compileFunction (t : Model) (p : Precision) :=
  Homogeneous.compileFunction t p.xtype argIndex (compileCminor p)

abbrev Arguments (p : Precision) (args : Bank p) :=
  Homogeneous.Arguments location (fun i => p.toVal (args i))

theorem compileFunction_call [ExternalCalls] {t : Model} {p : Precision}
    {f : Cminor.Function} {code : Block} (gen : compileFunction t p f = some code)
    (rs : Bank p) {args : Bank p}
    {vs : List Val} (actual : Arguments p args (loc_arguments t f.fn_sig) vs)
    {ge : Cminor.genv} {m m' : Mem} {tr : Trace} {v : Val}
    (call : Cminor.EvalFuncall ge m (.Internal f) vs tr m' v) :
    tr = E0 ∧ ∃ z, v = p.toVal z ∧ p.same (run t p args code rs 0) z := by
  obtain ⟨ht, _, _, _, _, _, agree, compiled, ev⟩ :=
    Homogeneous.compiled_call argIndex_location gen actual call
  exact ⟨ht, compileCminor_correct (t := t) (args := args) rs agree compiled ev⟩

def emitFunction (t : Model) (p : Precision) (name : String) (f : Cminor.Function) :=
  (compileFunction t p f).bind (emitBlock p name)

theorem emitFunction_call [ExternalCalls] {t : Model} {p : Precision}
    {f : Cminor.Function} {name text : String} (gen : emitFunction t p name f = some text)
    (rs : Bank p) {args : Bank p}
    {vs : List Val} (actual : Arguments p args (loc_arguments t f.fn_sig) vs)
    {ge : Cminor.genv} {m m' : Mem} {tr : Trace} {v : Val}
    (call : Cminor.EvalFuncall ge m (.Internal f) vs tr m' v) :
    ∃ code, compileFunction t p f = some code ∧ emitBlock p name code = some text ∧
      tr = E0 ∧ ∃ z, v = p.toVal z ∧ p.same (run t p args code rs 0) z := by
  obtain ⟨code, compiled, printed⟩ := Option.bind_eq_some_iff.mp gen
  exact ⟨code, compiled, printed, compileFunction_call compiled rs actual call⟩

end LCC.RISCV.FP
