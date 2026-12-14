/-
  A raw-source interpretation for finite structured loops. The judgment
  does not mention any typed program, compiler output or fixed budget.
-/
import LCC.Driver.Integration.Language
import LCC.Cparser.ElabLoopAdequacy

namespace LCC.Integration.LoopSource

open Cparser

/-- The original source declaration groups and loop exits are interpreted
    by inductive rules. No observation budget occurs in this judgment. -/
def Returns (env : Preprocess.Env) (name source : String) (r : Int32) : Prop :=
  ∃ text tokens ast,
    Preprocess.Translates env source text ∧
    Parse.tokens_stream name text = .ok tokens ∧ Parse.Accepts tokens ast ∧
    ElabProof.Loops.Terminates ast r

variable {env : Preprocess.Env} {name source text : String}
  {a b : Int32} {ast : List definition} {n : Nat}

theorem Returns.of_parse (hp : Preprocess.Translates env source text)
    (ha : Parse.parse_string name text = .ok ast)
    (he : ElabProof.Loops.evalProgram n ast = some a) :
    Returns env name source a := by
  obtain ⟨raw, classified, tokens, hl, hc, hclass, hm, _, tree, ht, _⟩ :=
    Parse.ParsedWith.exact (Parse.parse_string_sound ha)
      Lexer.tokenize_eof Lexer.concatStringLiterals_eof
  exact ⟨text, tokens, ast, hp,
    (Parse.tokens_stream_iff ..).mpr ⟨raw, classified, hl, hc, hclass, hm⟩, ⟨tree, ht⟩,
    ElabProof.Loops.evalProgram_terminates he⟩

theorem returns_iff :
    Returns env name source a ↔ ∃ text ast n, Preprocess.Translates env source text ∧
      Parse.parse_string name text = .ok ast ∧ ElabProof.Loops.evalProgram n ast = some a := by
  constructor
  · rintro ⟨txt, ts, p, hp, hs, ht, derived⟩
    obtain ⟨k, hv⟩ := ElabProof.Loops.terminates_iff.mp derived
    obtain ⟨_, _, hl, _, hclass, hm⟩ := (Parse.tokens_stream_iff ..).mp hs
    have eof := Lexer.concatStringLiterals_eof hm (hclass.terminated (Lexer.tokenize_eof hl))
    exact ⟨txt, p, k, hp, (Parse.parse_string_exact_iff hs eof p).mpr ht, hv⟩
  · rintro ⟨_, _, _, hp, ha, he⟩
    exact .of_parse hp ha he

theorem Returns.unique (ha : Returns env name source a) (hb : Returns env name source b) :
    a = b := by
  obtain ⟨_, _, _, hp, pa, ea⟩ := returns_iff.mp ha
  obtain ⟨_, _, _, hq, pb, eb⟩ := returns_iff.mp hb
  cases hp.unique hq
  cases Except.ok.inj (pa.symm.trans pb)
  exact ElabProof.Loops.evalProgram_unique ea eb

def observe (env : Preprocess.Env) (name source : String) (n : Nat) : Option Int32 := do
  let txt ← Preprocess.run env source
  let p ← (Parse.parse_string name txt).toOption
  ElabProof.Loops.evalProgram n p

theorem observe_sound (h : observe env name source n = some a) : Returns env name source a := by
  obtain ⟨txt, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, ha, hv⟩ := Option.bind_eq_some_iff.mp h
  have parsed : Parse.parse_string name txt = .ok p := by
    cases eq : Parse.parse_string name txt <;> simp [eq, Except.toOption] at ha
    rw [ha]
  exact .of_parse (Preprocess.run_sound hp) parsed hv

/-- Both the preprocessing and source budgets may be increased
    independently above the derived bounds. -/
theorem Returns.complete (h : Returns env name source a) :
    ∃ n, ∀ m, n ≤ m → Preprocess.Sufficient fun k =>
      observe {env with fuel := k} name source m = some a := by
  obtain ⟨txt, p, n, hp, ha, he⟩ := returns_iff.mp h
  obtain ⟨k,hk⟩ := hp.complete
  refine ⟨n, fun m le => ⟨k, fun j hj => ?_⟩⟩
  simp [observe, hk j hj, ha, Except.toOption, ElabProof.Loops.evalProgram_mono he le]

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

end LCC.Integration.LoopSource
