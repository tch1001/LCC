/-
  LCC — Lean C Compiler
  Port of MenhirLib `Grammar.v` — the grammar interface of a verified
  LR(1) parser, and the definition of parse trees and their semantics.

  Conventions:
  - Coq's module types `Alphs` and `T` are merged into the single bundled
    structure `Grammar` (Lean has no module functors); the `Symbol`
    functor becomes the parametric inductive `Symbol` together with its
    `Alphabet` instance, and the `Defs` functor becomes definitions
    parametrized by `(G : Grammar)`.
  - The `Alphabet` fields of `Grammar` are registered as instances so the
    typeclass machinery of `Alphabet.lean` applies to `G.terminal`, etc.
-/
import LCC.MenhirLib.Alphabet

namespace LCC.MenhirLib

/-! ## Symbols (Coq functor `Grammar.Symbol`) -/

/-- `Grammar.Symbol.symbol`: a symbol is either a terminal or a
    nonterminal. -/
inductive Symbol (terminal nonterminal : Type) : Type where
  | T (t : terminal)
  | NT (nt : nonterminal)

namespace Symbol

variable {terminal nonterminal : Type}

/-- The comparison underlying `Grammar.SymbolAlph`: terminals compare
    greater than nonterminals; both kinds are compared componentwise. -/
def compareSymb [Comparable terminal] [Comparable nonterminal] :
    Symbol terminal nonterminal → Symbol terminal nonterminal → Ordering
  | .T _, .NT _ => .gt
  | .NT _, .T _ => .lt
  | .T x, .T y => Comparable.compare x y
  | .NT x, .NT y => Comparable.compare x y

/-- `Comparable` part of `Grammar.SymbolAlph`. -/
instance instComparable [Comparable terminal] [Comparable nonterminal] :
    Comparable (Symbol terminal nonterminal) where
  compare := compareSymb
  compare_antisym x y := by
    cases x <;> cases y <;>
      first
        | exact compare_antisym _ _
        | rfl
  compare_trans x y z c h1 h2 := by
    cases x <;> cases y <;> cases z <;>
      first
        | exact compare_trans _ _ _ c h1 h2
        | exact h1
        | exact h2
        | exact nomatch h1.trans h2.symm

/-- `ComparableLeibnizEq` part of `Grammar.SymbolAlph`. -/
instance instComparableLeibnizEq [Comparable terminal] [Comparable nonterminal]
    [ComparableLeibnizEq terminal] [ComparableLeibnizEq nonterminal] :
    ComparableLeibnizEq (Symbol terminal nonterminal) where
  compare_eq x y h := by
    cases x <;> cases y
    · exact congrArg T (compare_eq _ _ h)
    · exact nomatch h
    · exact nomatch h
    · exact congrArg NT (compare_eq _ _ h)

/-- `Finite` part of `Grammar.SymbolAlph`. -/
instance instFinite [Finite terminal] [Finite nonterminal] :
    Finite (Symbol terminal nonterminal) where
  all_list := (all_list.map T) ++ (all_list.map NT)
  all_list_forall x := by
    cases x with
    | T t =>
      exact List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨t, all_list_forall t, rfl⟩))
    | NT nt =>
      exact List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨nt, all_list_forall nt, rfl⟩))

/-- `Grammar.SymbolAlph`. -/
instance SymbolAlph [Alphabet terminal] [Alphabet nonterminal] :
    Alphabet (Symbol terminal nonterminal) where
  AlphabetComparable := instComparable
  AlphabetComparableLeibnizEq := instComparableLeibnizEq
  AlphabetFinite := instFinite

end Symbol

/-! ## Curried function types -/

/-- `Grammar.arrows_right`: `arrows_right A [B; C]` is `B → C → A`.
    Reducible so that dependent pattern matching (`ptl_sem`) can unfold
    it definitionally. -/
abbrev arrows_right (A : Type) (l : List Type) : Type :=
  l.foldr (fun X Y => X → Y) A

/-! ## The grammar interface (Coq module type `Grammar.T`) -/

/-- `Grammar.T`: the bundled description of a grammar.  Combines Coq's
    `Alphs` (terminal/nonterminal alphabets), the `Symbol` functor
    output, and the parameters of module type `T`. -/
structure Grammar where
  /-- `Alphs.terminal`. -/
  terminal : Type
  /-- `Alphs.nonterminal`. -/
  nonterminal : Type
  /-- `Alphs.TerminalAlph`. -/
  TerminalAlph : Alphabet terminal
  /-- `Alphs.NonTerminalAlph`. -/
  NonTerminalAlph : Alphabet nonterminal
  /-- `T.symbol_semantic_type`. -/
  symbol_semantic_type : Symbol terminal nonterminal → Type
  /-- `T.production`. -/
  production : Type
  /-- `T.ProductionAlph`. -/
  ProductionAlph : Alphabet production
  /-- `T.prod_lhs`. -/
  prod_lhs : production → nonterminal
  /-- `T.prod_rhs_rev` (the RHS of a production, in reversed order). -/
  prod_rhs_rev : production → List (Symbol terminal nonterminal)
  /-- `T.prod_action`: semantic action, curried, arguments in reverse
      order. -/
  prod_action : ∀ p : production,
    arrows_right (symbol_semantic_type (.NT (prod_lhs p)))
      ((prod_rhs_rev p).map symbol_semantic_type)
  /-- `T.token`. -/
  token : Type
  /-- `T.token_term`. -/
  token_term : token → terminal
  /-- `T.token_sem`. -/
  token_sem : ∀ tok : token, symbol_semantic_type (.T (token_term tok))

/-- The symbol alphabet of a grammar (output of Coq's `Symbol` functor
    inside `T`). -/
abbrev Grammar.symbol (G : Grammar) : Type := Symbol G.terminal G.nonterminal

instance (G : Grammar) : Alphabet G.terminal := G.TerminalAlph
instance (G : Grammar) : Alphabet G.nonterminal := G.NonTerminalAlph
instance (G : Grammar) : Alphabet G.production := G.ProductionAlph

/-! ## Parse trees and semantics (Coq functor `Grammar.Defs`) -/

mutual
  /-- `Grammar.Defs.parse_tree`: one way of recognizing a word with a
      head symbol; semantic values are stored at the leaves. -/
  inductive ParseTree (G : Grammar) : G.symbol → List G.token → Type where
    /-- `Terminal_pt`. -/
    | Terminal_pt (tok : G.token) : ParseTree G (.T (G.token_term tok)) [tok]
    /-- `Non_terminal_pt`. -/
    | Non_terminal_pt (prod : G.production) {word : List G.token}
        (ptl : ParseTreeList G (G.prod_rhs_rev prod) word) :
        ParseTree G (.NT (G.prod_lhs prod)) word

  /-- `Grammar.Defs.parse_tree_list` (the list of head symbols is
      reversed). -/
  inductive ParseTreeList (G : Grammar) : List G.symbol → List G.token → Type where
    /-- `Nil_ptl`. -/
    | Nil_ptl : ParseTreeList G [] []
    /-- `Cons_ptl`. -/
    | Cons_ptl {head_symbolsq : List G.symbol} {wordq : List G.token}
        (ptl : ParseTreeList G head_symbolsq wordq)
        {head_symbolt : G.symbol} {wordt : List G.token}
        (pt : ParseTree G head_symbolt wordt) :
        ParseTreeList G (head_symbolt :: head_symbolsq) (wordq ++ wordt)
end

mutual
  /-- `Grammar.Defs.pt_sem`: the semantic value of a parse tree. -/
  def pt_sem {G : Grammar} :
      ∀ {head_symbol : G.symbol} {word : List G.token},
        ParseTree G head_symbol word → G.symbol_semantic_type head_symbol
    | _, _, .Terminal_pt tok => G.token_sem tok
    | _, _, .Non_terminal_pt prod ptl => ptl_sem ptl (G.prod_action prod)

  /-- `Grammar.Defs.ptl_sem`. -/
  def ptl_sem {G : Grammar} :
      ∀ {A : Type} {head_symbols : List G.symbol} {word : List G.token},
        ParseTreeList G head_symbols word →
        arrows_right A (head_symbols.map G.symbol_semantic_type) → A
    | _, _, _, .Nil_ptl, act => act
    | _, _, _, .Cons_ptl q t, act => ptl_sem q (act (pt_sem t))
end

mutual
  /-- `Grammar.Defs.pt_size`. -/
  def pt_size {G : Grammar} :
      ∀ {head_symbol : G.symbol} {word : List G.token},
        ParseTree G head_symbol word → Nat
    | _, _, .Terminal_pt _ => 1
    | _, _, .Non_terminal_pt _ l => ptl_size l + 1

  /-- `Grammar.Defs.ptl_size`. -/
  def ptl_size {G : Grammar} :
      ∀ {head_symbols : List G.symbol} {word : List G.token},
        ParseTreeList G head_symbols word → Nat
    | _, _, .Nil_ptl => 0
    | _, _, .Cons_ptl q t => pt_size t + ptl_size q
end

end LCC.MenhirLib
