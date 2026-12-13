/-
  Execute Clight after local simplification by lowering through Csharpminor
  and Cminor. Only the deployed target enters the validated Asm pipeline.
-/
import LCC.Target.Cshmgen
import LCC.Target.CminorgenBackend

namespace LCC.Target.Cshmgen

theorem symbols_preserved {t : Target} {p : Clight.program} {q : Csharpminor.program}
    (h : translProgram t p = .ok q) (id : Ident) :
    Genv.find_symbol (Genv.globalenv q) id =
      Genv.find_symbol (Genv.globalenv (Ctypes.program_of_program p)) id := by
  obtain ⟨ce, _, hq⟩ := Res.bind_inversion h
  let mf := fun (_ : Clight.program) f g => ∃ i, translFundef ce i f = .ok g
  let mv := fun (_ : Ctypes.type) (_ : Unit) => True
  have hm := match_transform_partial_program2 mf mv (translFundef ce) LCC.Cshmgen.transl_globvar
    p (Ctypes.program_of_program p) q hq (fun i _ _ hi => ⟨i, hi⟩) (fun _ _ _ _ => trivial)
  exact (Genv.globalenvs_match mf mv p _ q hm).mge_symb id

theorem translProgram_correct [ExternalCalls] {p : Clight.program} {q : Csharpminor.program}
    (h : translProgram built p = .ok q) :
    Smallstep.ForwardSimulation (Clight.semantics2 p) (Csharpminor.semantics q) := by
  rw [translProgram_built] at h
  exact Cshmgenproof.transl_program_correct p q (Cshmgenproof.transf_program_match h)

def execute (t : Target) (p : Clight.program) (input : Cminor.VolatileInput)
    (fuel : Nat) : Res (Option (Trace × Int32 × Mem)) := do
  let q ← translProgram t p
  Cminorgen.execute t q input fuel

theorem execute_sound {t : Target} {p : Clight.program} {input : Cminor.VolatileInput}
    {fuel : Nat} {tr : Trace} {n : Int32} {m : Mem} (other : LCC.Cminor.genv → Cminor.Effects)
    (h : execute t p input fuel = .ok (some (tr,n,m))) :
    ∃ q r, translProgram t p = .ok q ∧ Cminorgen.translProgram t q = .ok r ∧
      ProgramBehaves (Cminor.standardSemantics t other r) (.Terminates tr n) := by
  obtain ⟨q,hq,he⟩ := Res.bind_inversion h
  obtain ⟨r,hr,hb⟩ := Cminorgen.execute_sound other he
  exact ⟨q,r,hq,hr,hb⟩

variable [CompilerOptions] [SelectOp.SymbolRelocationOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

def compileFor (t : Target) (cfg : Configuration.Config) (requested : Option String)
    (p : Clight.program) : Res Asm.program := do
  let q ← translProgram t p
  Cminorgen.compileFor t cfg requested q

theorem compileFor_iff [Compiler.CompilerPrinters] (t : Target) (cfg : Configuration.Config)
    (requested : Option String) (p : Clight.program) (out : Asm.program) :
    compileFor t cfg requested p = .ok out ↔
      t = built ∧ cfg.target? = some t ∧ (∀ name ∈ requested, name ∈ t.names) ∧
      ∃ q r, LCC.Cshmgen.transl_program p = .ok q ∧ LCC.Cminorgen.transl_program q = .ok r ∧
        Compiler.transf_cminor_program r = .ok out := by
  constructor
  · intro h
    obtain ⟨q, hq, hc⟩ := Res.bind_inversion h
    obtain ⟨rfl, hcfg, hn, r, hr, ho⟩ := (Cminorgen.compileFor_iff ..).mp hc
    rw [translProgram_built] at hq
    exact ⟨rfl, hcfg, hn, q, r, hq, hr, ho⟩
  · rintro ⟨rfl, hcfg, hn, q, r, hq, hr, ho⟩
    simp only [compileFor, translProgram_built, hq, Res.bind_def, Res.bind]
    exact (Cminorgen.compileFor_iff ..).mpr ⟨rfl, hcfg, hn, r, hr, ho⟩

variable [ExternalCalls] {t : Target} {cfg : Configuration.Config} {requested : Option String}
  {p : Clight.program} {out : Asm.program}

theorem compileFor_simulation (hc : compileFor t cfg requested p = .ok out) :
    Smallstep.ForwardSimulation (Clight.semantics2 p) (Asm.semantics out) := by
  obtain ⟨q, hq, ho⟩ := Res.bind_inversion hc
  obtain ⟨rfl, _⟩ := (Cminorgen.compileFor_iff ..).mp ho
  exact Smallstep.compose_forward_simulations (translProgram_correct hq)
    (Cminorgen.compileFor_simulation ho)

theorem execute_compiled {input : Cminor.VolatileInput} {fuel : Nat} {tr : Trace}
    {n : Int32} {m : Mem} (hr : execute t p input fuel = .ok (some (tr, n, m)))
    (hc : compileFor t cfg requested p = .ok out) :
    ProgramBehaves (Asm.semantics out) (.Terminates tr n) := by
  obtain ⟨q, hq, ho⟩ := Res.bind_inversion hc
  simp only [execute, hq, Res.bind_def, Res.bind] at hr
  exact Cminorgen.execute_compiled hr ho

end LCC.Target.Cshmgen
