/-
  Interpretation of a raw source text as a unit of int functions. The
  judgment refers to the preprocessor, the grammar and the Cabs rules. It
  mentions no typed program, compiler output or budget.
-/
import LCC.Driver.Integration.LoopLanguage
import LCC.Cparser.ElabFunConservative

namespace LCC.Integration.UnitSource

open Cparser ElabProof

/-- Execution of main under the inductive rules for the original tree. -/
def Returns (env : Preprocess.Env) (name source : String) (r : Int32) : Prop :=
  ∃ text tokens ast,
    Preprocess.Translates env source text ∧
    Parse.tokens_stream name text = .ok tokens ∧ Parse.Accepts tokens ast ∧
    Functions.Terminates ast r

variable {env : Preprocess.Env} {name source text : String}
  {a b : Int32} {ast : List definition} {n : Nat}

theorem Returns.of_parse (hp : Preprocess.Translates env source text)
    (ha : Parse.parse_string name text = .ok ast) (he : Functions.Terminates ast a) :
    Returns env name source a := by
  obtain ⟨raw, classified, tokens, hl, hc, hclass, hm, _, tree, ht, _⟩ :=
    Parse.ParsedWith.exact (Parse.parse_string_sound ha)
      Lexer.tokenize_eof Lexer.concatStringLiterals_eof
  exact ⟨text, tokens, ast, hp,
    (Parse.tokens_stream_iff ..).mpr ⟨raw, classified, hl, hc, hclass, hm⟩, ⟨tree, ht⟩, he⟩

theorem returns_terminates_iff :
    Returns env name source a ↔ ∃ text ast, Preprocess.Translates env source text ∧
      Parse.parse_string name text = .ok ast ∧ Functions.Terminates ast a := by
  constructor
  · rintro ⟨txt, ts, p, hp, hs, ht, he⟩
    obtain ⟨_, _, hl, _, hclass, hm⟩ := (Parse.tokens_stream_iff ..).mp hs
    have eof := Lexer.concatStringLiterals_eof hm (hclass.terminated (Lexer.tokenize_eof hl))
    exact ⟨txt, p, hp, (Parse.parse_string_exact_iff hs eof p).mpr ht, he⟩
  · rintro ⟨_, _, hp, ha, he⟩
    exact .of_parse hp ha he

theorem returns_iff :
    Returns env name source a ↔ ∃ text ast n, Preprocess.Translates env source text ∧
      Parse.parse_string name text = .ok ast ∧ Functions.evalProgram n ast = some a := by
  simp only [returns_terminates_iff, Functions.terminates_iff, exists_and_left]

theorem Returns.unique (ha : Returns env name source a) (hb : Returns env name source b) :
    a = b := by
  obtain ⟨_, _, hp, pa, ea⟩ := returns_terminates_iff.mp ha
  obtain ⟨_, _, hq, pb, eb⟩ := returns_terminates_iff.mp hb
  cases hp.unique hq
  cases Except.ok.inj (pa.symm.trans pb)
  exact ea.unique eb

def observe (env : Preprocess.Env) (name source : String) (n : Nat) : Option Int32 := do
  let txt ← Preprocess.run env source
  let p ← (Parse.parse_string name txt).toOption
  Functions.evalProgram n p

theorem observe_sound (h : observe env name source n = some a) : Returns env name source a := by
  obtain ⟨txt, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, ha, hv⟩ := Option.bind_eq_some_iff.mp h
  have parsed : Parse.parse_string name txt = .ok p := by
    cases eq : Parse.parse_string name txt <;> simp [eq, Except.toOption] at ha
    rw [ha]
  exact .of_parse (Preprocess.run_sound hp) parsed (Functions.terminates_iff.mpr ⟨n, hv⟩)

/-- The preprocessing and source budgets can grow independently. -/
theorem Returns.complete (h : Returns env name source a) :
    ∃ n, ∀ m, n ≤ m → Preprocess.Sufficient fun k =>
      observe {env with fuel := k} name source m = some a := by
  obtain ⟨txt, p, n, hp, ha, he⟩ := returns_iff.mp h
  obtain ⟨k, hk⟩ := hp.complete
  refine ⟨n, fun m le => ⟨k, fun j hj => ?_⟩⟩
  simp [observe, hk j hj, ha, Except.toOption, Functions.evalProgram_mono he le]

theorem observe_iff :
    (∃ k n, observe {env with fuel := k} name source n = some a) ↔
    Returns env name source a := by
  constructor
  · rintro ⟨k, n, h⟩
    exact observe_sound (env := {env with fuel := k}) h
  · intro h
    obtain ⟨n, ok⟩ := h.complete
    obtain ⟨k, bound⟩ := ok n (Nat.le_refl _)
    exact ⟨k, n, bound k (Nat.le_refl _)⟩

private theorem body {ast n v} (h : Loops.evalProgram n ast = some v) :
    ∃ ss, sourceBody ast = some ss := by
  obtain _ | _ | n := n
  · contradiction
  · contradiction
  obtain ⟨ss, h, _⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ss, h⟩

/-- A text covered by this language and the earlier language of single
    functions has the same value in both. -/
theorem Returns.compatible (h : Returns env name source a)
    (k : LoopSource.Returns env name source b) : a = b := by
  obtain ⟨_, _, hp, pa, ea⟩ := returns_terminates_iff.mp h
  obtain ⟨_, _, n, hq, pb, eb⟩ := LoopSource.returns_iff.mp k
  cases hp.unique hq
  cases Except.ok.inj (pa.symm.trans pb)
  exact (ea.withoutCalls (body eb).choose_spec).unique (Loops.evalProgram_terminates eb)

end LCC.Integration.UnitSource
