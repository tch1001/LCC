/-
  Raw C to the PowerPC word instruction model. The only source fragment
  here consists of typed integer expressions independent of data layout.
  Use the same initial fresh-identifier oracle as the driver.
-/
import LCC.Driver.Integration.Frontend
import LCC.Driver.Integration.Emit
import LCC.PowerPC.MainTargetproof

namespace LCC.Integration.PPC

open Cparser PowerPC Driver.FrontendHook

def emit (cfg : Config) (tr : Translation) : Option (List Byte) :=
  letI : CompilerOptions := Clflags.compilerOptions {}
  letI : SimplExpr.FreshIdentOracle := Pipeline.freshIdentOracle tr.c2cState.atoms
  PowerPC.Compiler.compile cfg.target tr.csyntax

def lower (tr : Translation) : Option Cminor.program :=
  letI : CompilerOptions := Clflags.compilerOptions {}
  letI : SimplExpr.FreshIdentOracle := Pipeline.freshIdentOracle tr.c2cState.atoms
  PowerPC.Compiler.lower tr.csyntax

/-- Require the direct Cabs grammar and a defined observation, without
    reading any target execution results. The backend separately checks
    its typed, layout-independent grammar and emits raw instruction bytes. -/
def compile (cfg : Config) (env : Preprocess.Env) (name source : String) :
    Option (List Byte) := do
  let text ← Preprocess.run env source
  let ast ← (Parse.parse_preprocessed_text name text).toOption
  if ElabProof.direct ast && ready {} name ast then
    let _ ← ElabProof.evalProgram ast
    let (tr, _) ← (run {} name text).toOption
    emit cfg tr
  else none

/-- Both the target-indexed Cminor run and actual PowerPC instruction
    bytes return the source value for every initial register assignment.
    This is an integer leaf invocation with no linker, loader or OS. -/
theorem sound [ExternalCalls] {cfg : Config} {env : Preprocess.Env}
    {name source : String} {image : List Byte} (h : compile cfg env name source = some image) :
    ∃ text c n, Preprocess.Translates env source text ∧ SourceReturns env name source n ∧
      Execution {} name text c ∧ emit cfg c.tr = some image ∧
      (∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b ↔ b = .Terminates E0 n) ∧
      ∀ rs, ∃ q rs' fuel m, lower c.tr = some q ∧
        Encoding.runBytes image rs = some rs' ∧ Leaf.Preserves rs rs' Leaf.workRegs ∧
        rs' 3 = n ∧ Target.Cminor.execute cfg.target q fuel = some (n, m) := by
  obtain ⟨text, prep, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ast, hp, h⟩ := Option.bind_eq_some_iff.mp h
  have parsed : Parse.parse_preprocessed_text name text = .ok ast := by
    cases eq : Parse.parse_preprocessed_text name text <;> simp [eq, Except.toOption] at hp
    rw [hp]
  split at h <;> try contradiction
  rename_i ok
  obtain ⟨hd, hr⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨n, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, hc, _, hsem⟩ := frontend_success (opts := {}) rfl parsed hd he hr
  have actual : run {} name text = .ok (c.tr, c.diagnostics) := hc.1
  simp only [actual, Except.toOption, Option.bind_eq_bind, Option.bind_some] at h
  have ht := Preprocess.run_sound prep
  refine ⟨text, c, n, ht, sourceReturns_parse_iff.mpr ⟨text, ast, ht, parsed, he⟩, hc, h, hsem, ?_⟩
  letI : CompilerOptions := Clflags.compilerOptions {}
  letI : SimplExpr.FreshIdentOracle := Pipeline.freshIdentOracle c.tr.c2cState.atoms
  letI : Cstrategy.StrategyDecisions (Csem.globalenv c.tr.csyntax) :=
    ⟨fun _ _ _ _ => Classical.propDecidable _, fun _ _ _ _ _ _ => Classical.propDecidable _⟩
  have safe : ∀ b, ProgramBehaves (Csem.semantics c.tr.csyntax) b → not_wrong b := by
    intro b hb
    rw [(hsem b).mp hb]
    trivial
  intro rs
  obtain ⟨r, hrun, _, hs⟩ := PowerPC.Compiler.compile_safe cfg.target _ image h safe rs
  have eq : r 3 = n := (ProgramBehavior.Terminates.inj ((hsem _).mp hs)).2
  obtain ⟨q, r', hq, hrun', preserved, fuel, m, exec⟩ :=
    PowerPC.Compiler.compile_execute cfg c.tr.csyntax image h rs
  cases Option.some.inj (hrun.symm.trans hrun')
  exact ⟨q, r, fuel, m, hq, hrun, preserved, eq, eq ▸ exec⟩

/-- The pure byte-to-byte part of the command. -/
def compileBytes (cfg : Config) (env : Preprocess.Env) (name : String) (src : ByteArray) :
    Option ByteArray := do
  let bytes ← withSourceBytes src (compile cfg env name)
  return ⟨(bytes.map (·.toNat.toUInt8)).toArray⟩

theorem compileBytes_sound [ExternalCalls] {cfg : Config} {env : Preprocess.Env}
    {name : String} {input output : ByteArray}
    (h : compileBytes cfg env name input = some output) :
    ∃ source n, source.toUTF8 = input ∧ SourceReturns env name source n ∧
      ∀ rs, ∃ rs', Encoding.runBytes (output.data.toList.map UInt8.toBitVec) rs = some rs' ∧
        Leaf.Preserves rs rs' Leaf.workRegs ∧ rs' 3 = n := by
  obtain ⟨bytes, hc, hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨source, utf, image⟩ := withSourceBytes_iff.mp hc
  obtain ⟨_, _, n, _, src, _, _, _, run⟩ := sound image
  cases hb
  refine ⟨source, n, utf, src, ?_⟩
  simp [Function.comp_def]
  intro rs
  obtain ⟨_, rs', _, _, _, hr, preserve, result, _⟩ := run rs
  exact ⟨rs', hr, preserve, result⟩

end LCC.Integration.PPC
