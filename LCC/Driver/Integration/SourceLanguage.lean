/-
  Interpretation of a raw source text in a given fragment of C. The
  judgment refers to the preprocessor, the grammar and the rules on the
  Cabs tree. It mentions no typed program or compiler output.
-/
import LCC.Driver.Integration.LoopLanguage
import LCC.Cparser.ElabScalarComplete

namespace LCC.Integration.Source

open Cparser

/-- The semantics of Cabs trees and of typed trees in one fragment, with a
    checker for pairs of them. A budget bounds loops and calls. The result
    of a unit is its exit value or, where functions of other units make
    events, the exit value with these events. -/
structure Language (α : Type := Int32) where
  eval : Nat → List definition → Option α
  mono : ∀ {n m src v}, eval n src = some v → n ≤ m → eval m src = some v
  validate : List definition → C.program → Bool
  run : Nat → C.program → Option α
  sound : ∀ {src p}, validate src p = true → ∀ n, eval n src = run n p

/-- All integer types, side effects in expressions, goto and switch. -/
def scalars : Language where
  eval := ElabProof.Scalars.evalProgram
  mono := ElabProof.Scalars.evalProgram_mono
  validate := ElabProof.Scalars.validate
  run := CSemantics.Scalars.runProgram
  sound ok := (ElabProof.Scalars.validate_sound ok).2

variable {α : Type}

/-- The text is a unit that terminates with this result. -/
def Returns (L : Language α) (env : Preprocess.Env) (name source : String) (r : α) : Prop :=
  ∃ text tokens ast n,
    Preprocess.Translates env source text ∧
    Parse.tokens_stream name text = .ok tokens ∧ Parse.Accepts tokens ast ∧
    L.eval n ast = some r

variable {L : Language α} {env : Preprocess.Env} {name source text : String}
  {a b : α} {ast : List definition} {n : Nat}

theorem Returns.of_parse (hp : Preprocess.Translates env source text)
    (ha : Parse.parse_string name text = .ok ast) (he : L.eval n ast = some a) :
    Returns L env name source a := by
  obtain ⟨raw, classified, tokens, hl, hc, hclass, hm, _, tree, ht, _⟩ :=
    Parse.ParsedWith.exact (Parse.parse_string_sound ha)
      Lexer.tokenize_eof Lexer.concatStringLiterals_eof
  exact ⟨text, tokens, ast, n, hp,
    (Parse.tokens_stream_iff ..).mpr ⟨raw, classified, hl, hc, hclass, hm⟩, ⟨tree, ht⟩, he⟩

/-- The grammar and the parser agree. -/
theorem returns_iff :
    Returns L env name source a ↔ ∃ text ast n, Preprocess.Translates env source text ∧
      Parse.parse_string name text = .ok ast ∧ L.eval n ast = some a := by
  constructor
  · rintro ⟨txt, ts, p, n, hp, hs, ht, he⟩
    obtain ⟨_, _, hl, _, hclass, hm⟩ := (Parse.tokens_stream_iff ..).mp hs
    have eof := Lexer.concatStringLiterals_eof hm (hclass.terminated (Lexer.tokenize_eof hl))
    exact ⟨txt, p, n, hp, (Parse.parse_string_exact_iff hs eof p).mpr ht, he⟩
  · rintro ⟨_, _, _, hp, ha, he⟩
    exact .of_parse hp ha he

theorem Language.unique {m : Nat} (ha : L.eval n ast = some a) (hb : L.eval m ast = some b) :
    a = b :=
  Option.some.inj ((L.mono ha (Nat.le_max_left n m)).symm.trans
    (L.mono hb (Nat.le_max_right n m)))

theorem Returns.unique (ha : Returns L env name source a) (hb : Returns L env name source b) :
    a = b := by
  obtain ⟨_, _, _, hp, pa, ea⟩ := returns_iff.mp ha
  obtain ⟨_, _, _, hq, pb, eb⟩ := returns_iff.mp hb
  cases hp.unique hq
  cases Except.ok.inj (pa.symm.trans pb)
  exact L.unique ea eb

def observe (L : Language α) (env : Preprocess.Env) (name source : String) (n : Nat) :
    Option α := do
  let txt ← Preprocess.run env source
  let p ← (Parse.parse_string name txt).toOption
  L.eval n p

theorem observe_sound (h : observe L env name source n = some a) :
    Returns L env name source a := by
  obtain ⟨txt, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, ha, hv⟩ := Option.bind_eq_some_iff.mp h
  have parsed : Parse.parse_string name txt = .ok p := by
    cases eq : Parse.parse_string name txt <;> simp [eq, Except.toOption] at ha
    rw [ha]
  exact .of_parse (Preprocess.run_sound hp) parsed hv

/-- The preprocessing and source budgets can grow independently. -/
theorem Returns.complete (h : Returns L env name source a) :
    ∃ n, ∀ m, n ≤ m → Preprocess.Sufficient fun k =>
      observe L {env with fuel := k} name source m = some a := by
  obtain ⟨txt, p, n, hp, ha, he⟩ := returns_iff.mp h
  obtain ⟨k, hk⟩ := hp.complete
  refine ⟨n, fun m le => ⟨k, fun j hj => ?_⟩⟩
  simp [observe, hk j hj, ha, Except.toOption, L.mono he le]

theorem observe_iff :
    (∃ k n, observe L {env with fuel := k} name source n = some a) ↔
    Returns L env name source a := by
  constructor
  · rintro ⟨k, n, h⟩
    exact observe_sound (env := {env with fuel := k}) h
  · intro h
    obtain ⟨n, ok⟩ := h.complete
    obtain ⟨k, bound⟩ := ok n (Nat.le_refl _)
    exact ⟨k, n, bound k (Nat.le_refl _)⟩

end LCC.Integration.Source
