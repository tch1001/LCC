import LCC.MenhirLib.Interpreter
import LCC.MenhirLib.Validator_complete

/-! # MenhirLib: completeness of the LR(1) interpreter

    Port of MenhirLib/Interpreter_complete.v: if a parse tree exists
    for the input word, the interpreter cannot fail — it either parses
    (producing the tree's semantics) or times out (and then the fuel
    was smaller than the tree's size bound).

    Design notes (see also docs/progress/MenhirLib-complete.md):

    * The dotted-parse-tree machinery (`PtZipper`/`PtlZipper`/`PtDot`)
      is a direct port; `init` and `full_word` are inductive
      parameters (Coq section variables).
    * Coq's convoy-pattern `match ptz ... end (Non_terminal_pt _ ptl)`
      in `next_ptd` is factored into `next_ptd_aux` (a definition with
      *variable* indices), the same move as `reduce_step_cont` in
      `Interpreter.lean`; the `reduce_step` completeness lemmas are
      stated against `next_ptd_aux` and `reduce_step_cont` and glued
      by `reduce_step_cont_irrel` (thunk proof-irrelevance).
    * Coq's `is_notnil` option trick in `build_pt_dot_from_pt` is kept
      (`ptl_isnotnil`), because destructing the `ParseTreeList` under
      a `Non_terminal_pt prod ptl` would require abstracting the
      non-variable index `G.prod_rhs_rev prod` (ill-typed motive);
      small `ptl_isnotnil_none`-style inversion lemmas replace Coq's
      inline `destruct ptl` firing under `EQ`.

    Coq source: MenhirLib/Interpreter_complete.v.
-/

namespace LCC.MenhirLib

namespace Interpreter_complete

open Interpreter Validator_complete

variable {G : Grammar} (A : Automaton G)

section Completeness_Proof

variable (hsafe : Validator_safe.safe A)
variable (hcomp : Validator_complete.complete A)

/-! ## Properties of the automaton deduced from completeness validation -/

include hcomp in
/-- `Interpreter_complete.nullable_stable`. -/
theorem nullable_stable' : nullable_stable A := hcomp.1

include hcomp in
/-- `Interpreter_complete.first_stable`. -/
theorem first_stable' : first_stable A := hcomp.2.1

include hcomp in
/-- `Interpreter_complete.start_future`. -/
theorem start_future' : start_future A := hcomp.2.2.1

include hcomp in
/-- `Interpreter_complete.terminal_shift`. -/
theorem terminal_shift' : terminal_shift A := hcomp.2.2.2.1

include hcomp in
/-- `Interpreter_complete.end_reduce`. -/
theorem end_reduce' : end_reduce A := hcomp.2.2.2.2.1

include hcomp in
/-- `Interpreter_complete.non_terminal_goto`. -/
theorem non_terminal_goto' : non_terminal_goto A := hcomp.2.2.2.2.2.1

include hcomp in
/-- `Interpreter_complete.start_goto`. -/
theorem start_goto' : start_goto A := hcomp.2.2.2.2.2.2.1

include hcomp in
/-- `Interpreter_complete.non_terminal_closed`. -/
theorem non_terminal_closed' : non_terminal_closed A := hcomp.2.2.2.2.2.2.2

/-! ## Correctness of the `nullable` and `first` predicates -/

mutual
/-- `Interpreter_complete.nullable_correct`: if the nullable predicate
    has been validated, then it is correct. -/
theorem nullable_correct (hns : nullable_stable A) :
    ∀ {head : G.symbol} {word : List G.token}, word = [] →
      ParseTree G head word → nullable_symb A head = true
  | _, _, hword, .Terminal_pt _ => nomatch hword
  | _, _, hword, .Non_terminal_pt prod ptl => by
      have hnull := hns prod
      rw [nullable_correct_list hns hword ptl] at hnull
      simpa [nullable_symb] using hnull

/-- `Interpreter_complete.nullable_correct_list`. -/
theorem nullable_correct_list (hns : nullable_stable A) :
    ∀ {heads : List G.symbol} {word : List G.token}, word = [] →
      ParseTreeList G heads word → nullable_word A heads = true
  | _, _, _, .Nil_ptl => rfl
  | _, _, hword, .Cons_ptl ptl pt => by
      rw [List.append_eq_nil_iff] at hword
      have ha := nullable_correct_list hns hword.1 ptl
      have hb := nullable_correct hns hword.2 pt
      simp only [nullable_word, List.all_cons, Bool.and_eq_true]
      exact ⟨hb, ha⟩
end

/-- `nullable_word` is invariant under `List.reverse` (Coq switches
    between `nullable_word word` and `nullable_word (rev word)` via
    `forallb_app`; one rewrite lemma is cleaner here). -/
theorem nullable_word_rev (word : List G.symbol) :
    nullable_word A word.reverse = nullable_word A word := by
  induction word with
  | nil => rfl
  | cons s q ih =>
      simp only [nullable_word, List.reverse_cons, List.all_append,
        List.all_cons, List.all_nil, Bool.and_true] at *
      rw [ih, Bool.and_comm]

/-- `Interpreter_complete.first_word_set_app` (auxiliary lemma for
    `first_correct`); stated with `nullable_word word1` instead of
    Coq's `nullable_word (rev word1)` (equivalent via
    `nullable_word_rev`). -/
theorem first_word_set_app (t : G.terminal) (word1 word2 : List G.symbol) :
    FSet.In t (first_word_set A (word1 ++ word2)) ↔
      FSet.In t (first_word_set A word1) ∨
      FSet.In t (first_word_set A word2) ∧ nullable_word A word1 = true := by
  induction word1 with
  | nil =>
      simp only [List.nil_append, first_word_set]
      constructor
      · intro h; exact Or.inr ⟨h, rfl⟩
      · rintro (h | ⟨h, _⟩)
        · exact absurd h FSet.empty_1
        · exact h
  | cons s word1 ih =>
      have hnwcons : nullable_word A (s :: word1) =
          (nullable_symb A s && nullable_word A word1) := by
        simp [nullable_word]
      cases hnull : nullable_symb A s with
      | true =>
          simp only [List.cons_append, first_word_set, hnull, if_true,
            hnwcons, Bool.true_and]
          constructor
          · intro h
            rcases FSet.union_1 h with h1 | h2
            · exact Or.inl (FSet.union_2 _ h1)
            · rcases ih.mp h2 with h3 | ⟨h3, h4⟩
              · exact Or.inl (FSet.union_3 _ h3)
              · exact Or.inr ⟨h3, h4⟩
          · rintro (h | ⟨h, h4⟩)
            · rcases FSet.union_1 h with h1 | h2
              · exact FSet.union_2 _ h1
              · exact FSet.union_3 _ (ih.mpr (Or.inl h2))
            · exact FSet.union_3 _ (ih.mpr (Or.inr ⟨h, h4⟩))
      | false =>
          simp only [List.cons_append, first_word_set, hnull, Bool.false_eq_true, if_false,
            hnwcons, Bool.false_and]
          constructor
          · exact fun h => Or.inl h
          · rintro (h | ⟨_, hfalse⟩)
            · exact h
            · simp at hfalse


/-- `app_buf` on `[]` (definitional; named for `simp`). -/
theorem nil_app_buf (b : Buffer G) : ([] : List G.token) ++ b = b := rfl

/-- `app_buf` on a cons (definitional; named for `simp`). -/
theorem cons_app_buf (t : G.token) (q : List G.token) (b : Buffer G) :
    ((t :: q : List G.token) ++ b : Buffer G) = Buffer.cons t (q ++ b) := rfl

mutual
/-- `Interpreter_complete.first_correct`: if the first predicate has
    been validated, then it is correct. -/
theorem first_correct (hns : nullable_stable A) (hfs : first_stable A) :
    ∀ {head : G.symbol} {word : List G.token}, ParseTree G head word →
      ∀ (t : G.token) (q : List G.token), word = t :: q →
      FSet.In (G.token_term t) (first_symb_set A head)
  | _, _, .Terminal_pt tok, t, _, hword => by
      injection hword with h1 _
      subst h1
      exact FSet.singleton_2 rfl
  | _, _, .Non_terminal_pt prod ptl, t, q, hword =>
      hfs prod _ (first_correct_list hns hfs ptl t q hword)

/-- `Interpreter_complete.first_correct_list`; Coq's `rev'` is
    `List.reverse`. -/
theorem first_correct_list (hns : nullable_stable A) (hfs : first_stable A) :
    ∀ {heads : List G.symbol} {word : List G.token},
      ParseTreeList G heads word →
      ∀ (t : G.token) (q : List G.token), word = t :: q →
      FSet.In (G.token_term t) (first_word_set A heads.reverse)
  | _, _, .Nil_ptl, _, _, hword => nomatch hword
  | _, _, .Cons_ptl (head_symbolsq := symbsq) (wordq := [])
        (head_symbolt := symbt) ptl pt, t, _, hword => by
      have hpt := first_correct hns hfs pt t _ hword
      have hnl : nullable_word A symbsq.reverse = true := by
        rw [nullable_word_rev]
        exact nullable_correct_list A hns rfl ptl
      rw [List.reverse_cons]
      refine (first_word_set_app A _ _ _).mpr (Or.inr ⟨?_, hnl⟩)
      simp only [first_word_set]
      cases hnull : nullable_symb A symbt with
      | true => simp only [if_true]; exact FSet.union_2 _ hpt
      | false => simp only [Bool.false_eq_true, if_false]; exact hpt
  | _, _, .Cons_ptl (wordq := w :: wq) (head_symbolt := symbt) ptl pt,
      t, _, hword => by
      injection hword with h1 _
      subst h1
      have ih := first_correct_list hns hfs ptl w wq rfl
      rw [List.reverse_cons]
      exact (first_word_set_app A _ _ _).mpr (Or.inl ih)
end

/-! ## Stack compatibility with a parse-tree list -/

/-- `Interpreter_complete.ptl_stack_compat`: a PTL is compatible with a
    stack if the top of the stack contains data representing this
    PTL. -/
def ptl_stack_compat : ∀ {symbs : List G.symbol} {word : List G.token},
    stack A → ParseTreeList G symbs word → stack A → Prop
  | _, _, stk0, .Nil_ptl, stk => stk0 = stk
  | _, _, stk0, .Cons_ptl (head_symbolt := symbt) ptl pt, stk =>
      match stk with
      | [] => False
      | ⟨st, sem⟩ :: stk =>
          ptl_stack_compat stk0 ptl stk ∧
          ∃ e : symbt = A.last_symb_of_non_init_state st,
            sem = cast (congrArg G.symbol_semantic_type e) (pt_sem pt)

/-- `Interpreter_complete.pop_stack_compat_pop_spec`: when a PTL is
    compatible with a stack, popping returns the PTL's semantics. -/
theorem pop_stack_compat_pop_spec {B : Type} :
    ∀ {symbs : List G.symbol} {word : List G.token}
      (ptl : ParseTreeList G symbs word) (stk stk0 : stack A)
      (action : arrows_right B (symbs.map G.symbol_semantic_type)),
      ptl_stack_compat A stk0 ptl stk →
      PopSpec A symbs stk action stk0 (ptl_sem ptl action)
  | _, _, .Nil_ptl, stk, stk0, action, hcompat => by
      simp only [ptl_stack_compat] at hcompat
      subst hcompat
      simp only [ptl_sem]
      exact .Nil_pop_spec _ _
  | _, _, .Cons_ptl (head_symbolt := symbt) ptl pt, stk, stk0, action,
      hcompat => by
      cases stk with
      | nil => exact hcompat.elim
      | cons cell stk =>
          obtain ⟨st, sem⟩ := cell
          obtain ⟨hcompat, e, hsem⟩ := hcompat
          subst e
          rw [cast_eq] at hsem
          subst hsem
          simp only [ptl_sem]
          exact .Cons_pop_spec _ _ _ _ _ _ _
            (pop_stack_compat_pop_spec ptl stk stk0 _ hcompat)

/-! ## Dotted parse trees (zippers) -/

variable (init : A.initstate) (full_word : List G.token)
variable (buffer_end : Buffer G)

mutual
/-- `Interpreter_complete.pt_zipper`: a parse tree with a hole,
    represented upside down (the root of the tree is a leaf of the
    zipper); `init` and `full_word` are Coq section variables, here
    inductive parameters. -/
inductive PtZipper (A : Automaton G) (init : A.initstate)
    (full_word : List G.token) : G.symbol → List G.token → Type where
  /-- `Top_ptz`. -/
  | Top_ptz : PtZipper A init full_word (.NT (A.start_nt init)) full_word
  /-- `Cons_ptl_ptz`. -/
  | Cons_ptl_ptz {head_symbolsq : List G.symbol} {wordq : List G.token}
      (ptl : ParseTreeList G head_symbolsq wordq)
      {head_symbolt : G.symbol} {wordt : List G.token}
      (ptlz : PtlZipper A init full_word (head_symbolt :: head_symbolsq)
        (wordq ++ wordt)) :
      PtZipper A init full_word head_symbolt wordt

/-- `Interpreter_complete.ptl_zipper`. -/
inductive PtlZipper (A : Automaton G) (init : A.initstate)
    (full_word : List G.token) : List G.symbol → List G.token → Type where
  /-- `Non_terminal_pt_ptlz`. -/
  | Non_terminal_pt_ptlz {prod : G.production} {word : List G.token}
      (ptz : PtZipper A init full_word (.NT (G.prod_lhs prod)) word) :
      PtlZipper A init full_word (G.prod_rhs_rev prod) word
  /-- `Cons_ptl_ptlz`. -/
  | Cons_ptl_ptlz {head_symbolsq : List G.symbol} {wordq : List G.token}
      {head_symbolt : G.symbol} {wordt : List G.token}
      (pt : ParseTree G head_symbolt wordt)
      (ptlz : PtlZipper A init full_word (head_symbolt :: head_symbolsq)
        (wordq ++ wordt)) :
      PtlZipper A init full_word head_symbolsq wordq
end

/-- `Interpreter_complete.pt_dot`: a dotted parse tree — a zipper
    combined with the subtree under the dot, in two flavors depending
    on the next action (reduce or shift). -/
inductive PtDot (A : Automaton G) (init : A.initstate)
    (full_word : List G.token) : Type where
  /-- `Reduce_ptd`. -/
  | Reduce_ptd {prod : G.production} {word : List G.token}
      (ptl : ParseTreeList G (G.prod_rhs_rev prod) word)
      (ptz : PtZipper A init full_word (.NT (G.prod_lhs prod)) word) :
      PtDot A init full_word
  /-- `Shift_ptd`. -/
  | Shift_ptd (tok : G.token) {symbolsq : List G.symbol}
      {wordq : List G.token}
      (ptl : ParseTreeList G symbolsq wordq)
      (ptlz : PtlZipper A init full_word (.T (G.token_term tok) :: symbolsq)
        (wordq ++ [tok])) :
      PtDot A init full_word

/-! ## Semantics, buffers, and item data of zippers -/

mutual
/-- `Interpreter_complete.ptlz_sem`. -/
def ptlz_sem : ∀ {hole_symbs : List G.symbol} {hole_word : List G.token},
    PtlZipper A init full_word hole_symbs hole_word →
    (∀ B : Type, arrows_right B (hole_symbs.map G.symbol_semantic_type) → B) →
    G.symbol_semantic_type (.NT (A.start_nt init))
  | _, _, .Non_terminal_pt_ptlz (prod := prod) ptz, k =>
      ptz_sem ptz (k _ (G.prod_action prod))
  | _, _, .Cons_ptl_ptlz pt ptlz, k =>
      ptlz_sem ptlz (fun B f => k B (f (pt_sem pt)))

/-- `Interpreter_complete.ptz_sem`. -/
def ptz_sem : ∀ {hole_symb : G.symbol} {hole_word : List G.token},
    PtZipper A init full_word hole_symb hole_word →
    G.symbol_semantic_type hole_symb →
    G.symbol_semantic_type (.NT (A.start_nt init))
  | _, _, .Top_ptz, sem => sem
  | _, _, .Cons_ptl_ptz ptl ptlz, sem =>
      ptlz_sem ptlz (fun B f => ptl_sem ptl (f sem))
end

/-- `Interpreter_complete.ptd_sem`. -/
def ptd_sem : PtDot A init full_word →
    G.symbol_semantic_type (.NT (A.start_nt init))
  | .Reduce_ptd (prod := prod) ptl ptz =>
      ptz_sem A init full_word ptz (ptl_sem ptl (G.prod_action prod))
  | .Shift_ptd tok ptl ptlz =>
      ptlz_sem A init full_word ptlz
        (fun _ f => ptl_sem ptl (f (G.token_sem tok)))

mutual
/-- `Interpreter_complete.ptlz_buffer`: the input left to be read when
    the parser is at this zipper. -/
def ptlz_buffer : ∀ {hole_symbs : List G.symbol}
    {hole_word : List G.token},
    PtlZipper A init full_word hole_symbs hole_word → Buffer G
  | _, _, .Non_terminal_pt_ptlz ptz => ptz_buffer ptz
  | _, _, .Cons_ptl_ptlz (wordt := wordt) _ ptlz => wordt ++ ptlz_buffer ptlz

/-- `Interpreter_complete.ptz_buffer`. -/
def ptz_buffer : ∀ {hole_symb : G.symbol} {hole_word : List G.token},
    PtZipper A init full_word hole_symb hole_word → Buffer G
  | _, _, .Top_ptz => buffer_end
  | _, _, .Cons_ptl_ptz _ ptlz => ptlz_buffer ptlz
end

/-- `Interpreter_complete.ptd_buffer`. -/
def ptd_buffer : PtDot A init full_word → Buffer G
  | .Reduce_ptd _ ptz => ptz_buffer A init full_word buffer_end ptz
  | .Shift_ptd tok _ ptlz =>
      Buffer.cons tok (ptlz_buffer A init full_word buffer_end ptlz)

/-- `Interpreter_complete.ptlz_prod`: the production whose RHS contains
    the hole. -/
def ptlz_prod : ∀ {hole_symbs : List G.symbol} {hole_word : List G.token},
    PtlZipper A init full_word hole_symbs hole_word → G.production
  | _, _, .Non_terminal_pt_ptlz (prod := prod) _ => prod
  | _, _, .Cons_ptl_ptlz _ ptlz => ptlz_prod ptlz

/-- `Interpreter_complete.ptlz_future`: the symbols to be recognized
    after the hole. -/
def ptlz_future : ∀ {hole_symbs : List G.symbol}
    {hole_word : List G.token},
    PtlZipper A init full_word hole_symbs hole_word → List G.symbol
  | _, _, .Non_terminal_pt_ptlz _ => []
  | _, _, .Cons_ptl_ptlz (head_symbolt := s) _ ptlz => s :: ptlz_future ptlz

/-- `Interpreter_complete.ptlz_lookahead`. -/
def ptlz_lookahead : ∀ {hole_symbs : List G.symbol}
    {hole_word : List G.token},
    PtlZipper A init full_word hole_symbs hole_word → G.terminal
  | _, _, .Non_terminal_pt_ptlz ptz =>
      G.token_term (ptz_buffer A init full_word buffer_end ptz).head
  | _, _, .Cons_ptl_ptlz _ ptlz => ptlz_lookahead ptlz

/-! ## The main invariant: stack compatibility with a dotted tree -/

mutual
/-- `Interpreter_complete.ptz_stack_compat`. -/
def ptz_stack_compat : ∀ {hole_symb : G.symbol}
    {hole_word : List G.token},
    stack A → PtZipper A init full_word hole_symb hole_word → Prop
  | _, _, stk, .Top_ptz => stk = []
  | _, _, stk, .Cons_ptl_ptz (head_symbolt := symbt) ptl ptlz =>
      ∃ stk0 : stack A,
        state_has_future A (state_of_stack A init stk)
          (ptlz_prod A init full_word ptlz)
          (symbt :: ptlz_future A init full_word ptlz)
          (ptlz_lookahead A init full_word buffer_end ptlz) ∧
        ptl_stack_compat A stk0 ptl stk ∧
        ptlz_stack_compat stk0 ptlz

/-- `Interpreter_complete.ptlz_stack_compat`. -/
def ptlz_stack_compat : ∀ {hole_symbs : List G.symbol}
    {hole_word : List G.token},
    stack A → PtlZipper A init full_word hole_symbs hole_word → Prop
  | _, _, stk, .Non_terminal_pt_ptlz ptz => ptz_stack_compat stk ptz
  | _, _, stk, .Cons_ptl_ptlz _ ptlz => ptlz_stack_compat stk ptlz
end

/-- `Interpreter_complete.ptd_stack_compat`. -/
def ptd_stack_compat : PtDot A init full_word → stack A → Prop
  | .Reduce_ptd (prod := prod) ptl ptz, stk =>
      ∃ stk0 : stack A,
        state_has_future A (state_of_stack A init stk) prod []
          (G.token_term (ptz_buffer A init full_word buffer_end ptz).head) ∧
        ptl_stack_compat A stk0 ptl stk ∧
        ptz_stack_compat A init full_word buffer_end stk0 ptz
  | .Shift_ptd tok ptl ptlz, stk =>
      ∃ stk0 : stack A,
        state_has_future A (state_of_stack A init stk)
          (ptlz_prod A init full_word ptlz)
          (.T (G.token_term tok) :: ptlz_future A init full_word ptlz)
          (ptlz_lookahead A init full_word buffer_end ptlz) ∧
        ptl_stack_compat A stk0 ptl stk ∧
        ptlz_stack_compat A init full_word buffer_end stk0 ptlz

/-- `Interpreter_complete.ptz_stack_compat_cons_state_has_future`. -/
theorem ptz_stack_compat_cons_state_has_future {symbsq : List G.symbol}
    {wordq : List G.token} {symbt : G.symbol} {wordt : List G.token}
    (stk : stack A) (ptl : ParseTreeList G symbsq wordq)
    (ptlz : PtlZipper A init full_word (symbt :: symbsq) (wordq ++ wordt))
    (h : ptz_stack_compat A init full_word buffer_end stk
      (.Cons_ptl_ptz ptl ptlz)) :
    state_has_future A (state_of_stack A init stk)
      (ptlz_prod A init full_word ptlz)
      (symbt :: ptlz_future A init full_word ptlz)
      (ptlz_lookahead A init full_word buffer_end ptlz) := by
  obtain ⟨stk0, hfut, _, _⟩ := h
  exact hfut

/-- `Interpreter_complete.ptlz_future_ptlz_prod` (Coq's `rev_append`
    unfolded to `reverse`/`++`). -/
theorem ptlz_future_ptlz_prod : ∀ {symbs : List G.symbol}
    {word : List G.token} (ptlz : PtlZipper A init full_word symbs word),
    (ptlz_future A init full_word ptlz).reverse ++ symbs =
      G.prod_rhs_rev (ptlz_prod A init full_word ptlz)
  | _, _, .Non_terminal_pt_ptlz _ => by
      simp [ptlz_future, ptlz_prod]
  | _, _, .Cons_ptl_ptlz (head_symbolt := symbt) _ ptlz' => by
      have ih := ptlz_future_ptlz_prod ptlz'
      simp only [ptlz_future, ptlz_prod, List.reverse_cons,
        List.append_assoc, List.singleton_append] at *
      exact ih

/-- `Interpreter_complete.ptlz_future_first`. -/
theorem ptlz_future_first (hns : nullable_stable A) (hfs : first_stable A) :
    ∀ {symbs : List G.symbol} {word : List G.token}
      (ptlz : PtlZipper A init full_word symbs word),
      FSet.In (G.token_term (ptlz_buffer A init full_word buffer_end ptlz).head)
        (first_word_set A (ptlz_future A init full_word ptlz)) ∨
      (G.token_term (ptlz_buffer A init full_word buffer_end ptlz).head =
        ptlz_lookahead A init full_word buffer_end ptlz ∧
        nullable_word A (ptlz_future A init full_word ptlz) = true)
  | _, _, .Non_terminal_pt_ptlz ptz => by
      simp only [ptlz_buffer, ptlz_future, ptlz_lookahead]
      exact Or.inr ⟨trivial, rfl⟩
  | _, _, .Cons_ptl_ptlz (head_symbolt := symbt) (wordt := []) pt ptlz' => by
      have hnull := nullable_correct A hns rfl pt
      have ih := ptlz_future_first hns hfs ptlz'
      simp only [ptlz_buffer, ptlz_future, ptlz_lookahead, nil_app_buf,
        first_word_set, hnull, if_true]
      rcases ih with h | ⟨heq, hnw⟩
      · exact Or.inl (FSet.union_3 _ h)
      · refine Or.inr ⟨heq, ?_⟩
        simp only [nullable_word, List.all_cons, hnull, Bool.true_and]
        exact hnw
  | _, _, .Cons_ptl_ptlz (head_symbolt := symbt) (wordt := tk :: wq) pt
      ptlz' => by
      have hfirst := first_correct A hns hfs pt tk wq rfl
      simp only [ptlz_buffer, ptlz_future, cons_app_buf, Buffer.head_cons,
        first_word_set]
      left
      cases hnull : nullable_symb A symbt with
      | true => simp only [if_true]; exact FSet.union_2 _ hfirst
      | false => simp only [Bool.false_eq_true, if_false]; exact hfirst


/-! ## Building the next dotted parse tree -/

/-- The Prop of Coq's inline `match symbs with [] => False | _ => True
    end` in `build_pt_dot_from_pt`'s `is_notnil` option. -/
def NonNil : List G.symbol → Prop
  | [] => False
  | _ :: _ => True

/-- Coq's inline `is_notnil` computation in `build_pt_dot_from_pt`,
    named so that lemmas can case on it without destructing `ptl`
    (whose index `G.prod_rhs_rev prod` is not a variable there).
    `PLift` because Lean's `Option` is `Type`-valued. -/
def ptl_isnotnil : ∀ {symbs : List G.symbol} {word : List G.token},
    ParseTreeList G symbs word → Option (PLift (NonNil (G := G) symbs))
  | _, _, .Nil_ptl => none
  | _, _, .Cons_ptl _ _ => some ⟨True.intro⟩

/-- Inversion: `ptl_isnotnil` returns `none` only on an empty symbol
    list (Coq destructs `ptl` under the `is_notnil` equation). -/
theorem ptl_isnotnil_none_symbs : ∀ {symbs : List G.symbol}
    {word : List G.token} (ptl : ParseTreeList G symbs word),
    ptl_isnotnil ptl = none → symbs = []
  | _, _, .Nil_ptl, _ => rfl
  | _, _, .Cons_ptl _ _, h => by simp [ptl_isnotnil] at h

/-- Inversion: `ptl_isnotnil = none` forces an empty word. -/
theorem ptl_isnotnil_none_word : ∀ {symbs : List G.symbol}
    {word : List G.token} (ptl : ParseTreeList G symbs word),
    ptl_isnotnil ptl = none → word = []
  | _, _, .Nil_ptl, _ => rfl
  | _, _, .Cons_ptl _ _, h => by simp [ptl_isnotnil] at h

/-- Inversion: `ptl_isnotnil = none` forces size 0. -/
theorem ptl_isnotnil_none_size : ∀ {symbs : List G.symbol}
    {word : List G.token} (ptl : ParseTreeList G symbs word),
    ptl_isnotnil ptl = none → ptl_size ptl = 0
  | _, _, .Nil_ptl, _ => rfl
  | _, _, .Cons_ptl _ _, h => by simp [ptl_isnotnil] at h

/-- Inversion: a `Nil_ptl`-shaped PTL is stack-compatible with any
    stack and itself. -/
theorem ptl_isnotnil_none_compat : ∀ {symbs : List G.symbol}
    {word : List G.token} (ptl : ParseTreeList G symbs word),
    ptl_isnotnil ptl = none → ∀ stk : stack A,
      ptl_stack_compat A stk ptl stk
  | _, _, .Nil_ptl, _, stk => by simp only [ptl_stack_compat]
  | _, _, .Cons_ptl _ _, h, _ => by simp [ptl_isnotnil] at h

mutual
/-- `Interpreter_complete.build_pt_dot_from_pt`: place the dot in
    front of the first action of the subtree `pt`. -/
def build_pt_dot_from_pt : ∀ {symb : G.symbol} {word : List G.token},
    ParseTree G symb word → PtZipper A init full_word symb word →
    PtDot A init full_word
  | _, _, .Terminal_pt tok, .Cons_ptl_ptz ptl ptlz =>
      .Shift_ptd tok ptl ptlz
  | _, _, .Non_terminal_pt prod ptl, ptz =>
      match ptl_isnotnil ptl with
      | none => .Reduce_ptd ptl ptz
      | some h =>
          build_pt_dot_from_pt_rec ptl h.down (.Non_terminal_pt_ptlz ptz)

/-- `Interpreter_complete.build_pt_dot_from_pt_rec`. -/
def build_pt_dot_from_pt_rec : ∀ {symbs : List G.symbol}
    {word : List G.token}, ParseTreeList G symbs word → NonNil symbs →
    PtlZipper A init full_word symbs word → PtDot A init full_word
  | _, _, .Nil_ptl, hnn, _ => hnn.elim
  | _, _, .Cons_ptl .Nil_ptl pt, _, ptlz =>
      build_pt_dot_from_pt pt (.Cons_ptl_ptz .Nil_ptl ptlz)
  | _, _, .Cons_ptl (.Cons_ptl ptl' pt') pt, _, ptlz =>
      build_pt_dot_from_pt_rec (.Cons_ptl ptl' pt') True.intro
        (.Cons_ptl_ptlz pt ptlz)
end

/-- `Interpreter_complete.build_pt_dot_from_ptl`. -/
def build_pt_dot_from_ptl : ∀ {symbs : List G.symbol}
    {word : List G.token}, ParseTreeList G symbs word →
    PtlZipper A init full_word symbs word → PtDot A init full_word
  | _, _, ptl, .Non_terminal_pt_ptlz ptz => .Reduce_ptd ptl ptz
  | _, _, ptl, .Cons_ptl_ptlz pt ptlz =>
      build_pt_dot_from_pt A init full_word pt (.Cons_ptl_ptz ptl ptlz)

/-- The inner convoy `match` of Coq's `next_ptd` (`match ptz in … end
    (Non_terminal_pt _ ptl)`), factored out with *variable* indices so
    that lemmas can case on `ptz` (same move as `reduce_step_cont`). -/
def next_ptd_aux : ∀ {symb : G.symbol} {word : List G.token},
    PtZipper A init full_word symb word → ParseTree G symb word →
    Option (PtDot A init full_word)
  | _, _, .Top_ptz, _ => none
  | _, _, .Cons_ptl_ptz ptl ptlz, pt =>
      some (build_pt_dot_from_ptl A init full_word (.Cons_ptl ptl pt) ptlz)

/-- `Interpreter_complete.next_ptd`. -/
def next_ptd : PtDot A init full_word → Option (PtDot A init full_word)
  | .Reduce_ptd (prod := prod) ptl ptz =>
      next_ptd_aux A init full_word ptz (.Non_terminal_pt prod ptl)
  | .Shift_ptd tok ptl ptlz =>
      some (build_pt_dot_from_ptl A init full_word
        (.Cons_ptl ptl (.Terminal_pt tok)) ptlz)

/-- `Interpreter_complete.next_ptd_iter`: iterate `next_ptd`
    `2 ^ log_n_steps` times. -/
def next_ptd_iter : PtDot A init full_word → Nat →
    Option (PtDot A init full_word)
  | ptd, 0 => next_ptd A init full_word ptd
  | ptd, log_n_steps + 1 =>
      match next_ptd_iter ptd log_n_steps with
      | none => none
      | some ptd => next_ptd_iter ptd log_n_steps

/-! ## The build functions behave well w.r.t. semantic values -/

mutual
/-- `Interpreter_complete.sem_build_from_pt`. -/
theorem sem_build_from_pt : ∀ {symb : G.symbol} {word : List G.token}
    (pt : ParseTree G symb word)
    (ptz : PtZipper A init full_word symb word),
    ptz_sem A init full_word ptz (pt_sem pt) =
      ptd_sem A init full_word
        (build_pt_dot_from_pt A init full_word pt ptz)
  | _, _, .Terminal_pt tok, .Cons_ptl_ptz ptl ptlz => by
      simp only [build_pt_dot_from_pt, ptd_sem, ptz_sem, pt_sem]
  | _, _, .Non_terminal_pt prod ptl, ptz => by
      simp only [build_pt_dot_from_pt]
      split
      · simp only [ptd_sem, pt_sem]
      · rename_i hnn _
        rw [← sem_build_from_pt_rec ptl hnn.down (.Non_terminal_pt_ptlz ptz)]
        simp only [ptlz_sem, pt_sem]

/-- `Interpreter_complete.sem_build_from_pt_rec`. -/
theorem sem_build_from_pt_rec : ∀ {symbs : List G.symbol}
    {word : List G.token} (ptl : ParseTreeList G symbs word)
    (hnn : NonNil symbs)
    (ptlz : PtlZipper A init full_word symbs word),
    ptlz_sem A init full_word ptlz (fun _ f => ptl_sem ptl f) =
      ptd_sem A init full_word
        (build_pt_dot_from_pt_rec A init full_word ptl hnn ptlz)
  | _, _, .Nil_ptl, hnn, _ => hnn.elim
  | _, _, .Cons_ptl .Nil_ptl pt, _, ptlz => by
      simp only [build_pt_dot_from_pt_rec]
      rw [← sem_build_from_pt pt (.Cons_ptl_ptz .Nil_ptl ptlz)]
      simp only [ptz_sem, ptl_sem]
  | _, _, .Cons_ptl (.Cons_ptl ptl' pt') pt, _, ptlz => by
      simp only [build_pt_dot_from_pt_rec]
      rw [← sem_build_from_pt_rec (.Cons_ptl ptl' pt') True.intro
        (.Cons_ptl_ptlz pt ptlz)]
      simp only [ptlz_sem, ptl_sem]
end

/-- `Interpreter_complete.sem_build_from_ptl`. -/
theorem sem_build_from_ptl : ∀ {symbs : List G.symbol}
    {word : List G.token} (ptl : ParseTreeList G symbs word)
    (ptlz : PtlZipper A init full_word symbs word),
    ptlz_sem A init full_word ptlz (fun _ f => ptl_sem ptl f) =
      ptd_sem A init full_word
        (build_pt_dot_from_ptl A init full_word ptl ptlz)
  | _, _, ptl, .Non_terminal_pt_ptlz ptz => by
      simp only [build_pt_dot_from_ptl, ptlz_sem, ptd_sem]
  | _, _, ptl, .Cons_ptl_ptlz pt ptlz => by
      simp only [build_pt_dot_from_ptl]
      rw [← sem_build_from_pt A init full_word pt (.Cons_ptl_ptz ptl ptlz)]
      simp only [ptlz_sem, ptz_sem]

/-! ## The build functions behave well w.r.t. buffers -/

mutual
/-- `Interpreter_complete.ptd_buffer_build_from_pt`. -/
theorem ptd_buffer_build_from_pt : ∀ {symb : G.symbol}
    {word : List G.token} (pt : ParseTree G symb word)
    (ptz : PtZipper A init full_word symb word),
    (word ++ ptz_buffer A init full_word buffer_end ptz : Buffer G) =
      ptd_buffer A init full_word buffer_end
        (build_pt_dot_from_pt A init full_word pt ptz)
  | _, _, .Terminal_pt tok, .Cons_ptl_ptz ptl ptlz => by
      simp only [build_pt_dot_from_pt, ptd_buffer, ptz_buffer,
        cons_app_buf, nil_app_buf]
  | _, _, .Non_terminal_pt prod ptl, ptz => by
      simp only [build_pt_dot_from_pt]
      split
      · rename_i heq
        have hw := ptl_isnotnil_none_word ptl heq
        subst hw
        simp only [ptd_buffer, nil_app_buf]
      · rename_i hnn heq
        rw [← ptd_buffer_build_from_pt_rec ptl hnn.down
          (.Non_terminal_pt_ptlz ptz)]
        simp only [ptlz_buffer]

/-- `Interpreter_complete.ptd_buffer_build_from_pt_rec`. -/
theorem ptd_buffer_build_from_pt_rec : ∀ {symbs : List G.symbol}
    {word : List G.token} (ptl : ParseTreeList G symbs word)
    (hnn : NonNil symbs)
    (ptlz : PtlZipper A init full_word symbs word),
    (word ++ ptlz_buffer A init full_word buffer_end ptlz : Buffer G) =
      ptd_buffer A init full_word buffer_end
        (build_pt_dot_from_pt_rec A init full_word ptl hnn ptlz)
  | _, _, .Nil_ptl, hnn, _ => hnn.elim
  | _, _, .Cons_ptl .Nil_ptl pt, _, ptlz => by
      simp only [build_pt_dot_from_pt_rec]
      rw [← ptd_buffer_build_from_pt pt (.Cons_ptl_ptz .Nil_ptl ptlz)]
      simp only [ptz_buffer, List.nil_append]
  | _, _, .Cons_ptl (.Cons_ptl ptl' pt') pt, _, ptlz => by
      simp only [build_pt_dot_from_pt_rec]
      rw [← ptd_buffer_build_from_pt_rec (.Cons_ptl ptl' pt') True.intro
        (.Cons_ptl_ptlz pt ptlz)]
      simp only [ptlz_buffer, app_buf_assoc]
end

/-- `Interpreter_complete.ptd_buffer_build_from_ptl`. -/
theorem ptd_buffer_build_from_ptl : ∀ {symbs : List G.symbol}
    {word : List G.token} (ptl : ParseTreeList G symbs word)
    (ptlz : PtlZipper A init full_word symbs word),
    ptlz_buffer A init full_word buffer_end ptlz =
      ptd_buffer A init full_word buffer_end
        (build_pt_dot_from_ptl A init full_word ptl ptlz)
  | _, _, ptl, .Non_terminal_pt_ptlz ptz => by
      simp only [build_pt_dot_from_ptl, ptlz_buffer, ptd_buffer]
  | _, _, ptl, .Cons_ptl_ptlz pt ptlz => by
      simp only [build_pt_dot_from_ptl]
      rw [← ptd_buffer_build_from_pt A init full_word buffer_end pt
        (.Cons_ptl_ptz ptl ptlz)]
      simp only [ptlz_buffer, ptz_buffer]

/-! ## Fuel accounting -/

mutual
/-- `Interpreter_complete.ptlz_cost`: the number of actions left after
    this zipper's hole. -/
def ptlz_cost : ∀ {hole_symbs : List G.symbol}
    {hole_word : List G.token},
    PtlZipper A init full_word hole_symbs hole_word → Nat
  | _, _, .Non_terminal_pt_ptlz ptz => ptz_cost ptz
  | _, _, .Cons_ptl_ptlz pt ptlz' => pt_size pt + ptlz_cost ptlz'

/-- `Interpreter_complete.ptz_cost`. -/
def ptz_cost : ∀ {hole_symb : G.symbol} {hole_word : List G.token},
    PtZipper A init full_word hole_symb hole_word → Nat
  | _, _, .Top_ptz => 0
  | _, _, .Cons_ptl_ptz _ ptlz' => 1 + ptlz_cost ptlz'
end

/-- `Interpreter_complete.ptd_cost`. -/
def ptd_cost : PtDot A init full_word → Nat
  | .Reduce_ptd _ ptz => ptz_cost A init full_word ptz
  | .Shift_ptd _ _ ptlz => 1 + ptlz_cost A init full_word ptlz

mutual
/-- `Interpreter_complete.ptd_cost_build_from_pt` (Coq's `S n` is
    `n + 1`). -/
theorem ptd_cost_build_from_pt : ∀ {symb : G.symbol}
    {word : List G.token} (pt : ParseTree G symb word)
    (ptz : PtZipper A init full_word symb word),
    pt_size pt + ptz_cost A init full_word ptz =
      ptd_cost A init full_word
        (build_pt_dot_from_pt A init full_word pt ptz) + 1
  | _, _, .Terminal_pt tok, .Cons_ptl_ptz ptl ptlz => by
      simp only [build_pt_dot_from_pt, ptd_cost, ptz_cost, pt_size]
      omega
  | _, _, .Non_terminal_pt prod ptl, ptz => by
      simp only [build_pt_dot_from_pt]
      split
      · rename_i heq
        have hsz := ptl_isnotnil_none_size ptl heq
        simp only [ptd_cost, pt_size, hsz]
        omega
      · rename_i hnn _
        have hrec := ptd_cost_build_from_pt_rec ptl hnn.down
          (.Non_terminal_pt_ptlz ptz)
        simp only [pt_size]
        simp only [ptlz_cost] at hrec
        omega

/-- `Interpreter_complete.ptd_cost_build_from_pt_rec`. -/
theorem ptd_cost_build_from_pt_rec : ∀ {symbs : List G.symbol}
    {word : List G.token} (ptl : ParseTreeList G symbs word)
    (hnn : NonNil symbs)
    (ptlz : PtlZipper A init full_word symbs word),
    ptl_size ptl + ptlz_cost A init full_word ptlz =
      ptd_cost A init full_word
        (build_pt_dot_from_pt_rec A init full_word ptl hnn ptlz)
  | _, _, .Nil_ptl, hnn, _ => hnn.elim
  | _, _, .Cons_ptl .Nil_ptl pt, _, ptlz => by
      have hpt := ptd_cost_build_from_pt pt (.Cons_ptl_ptz .Nil_ptl ptlz)
      simp only [build_pt_dot_from_pt_rec]
      simp only [ptz_cost, ptl_size] at *
      omega
  | _, _, .Cons_ptl (.Cons_ptl ptl' pt') pt, _, ptlz => by
      have hrec := ptd_cost_build_from_pt_rec (.Cons_ptl ptl' pt')
        True.intro (.Cons_ptl_ptlz pt ptlz)
      simp only [build_pt_dot_from_pt_rec]
      simp only [ptlz_cost, ptl_size] at *
      omega
end

/-- `Interpreter_complete.ptd_cost_build_from_ptl`. -/
theorem ptd_cost_build_from_ptl : ∀ {symbs : List G.symbol}
    {word : List G.token} (ptl : ParseTreeList G symbs word)
    (ptlz : PtlZipper A init full_word symbs word),
    ptlz_cost A init full_word ptlz =
      ptd_cost A init full_word
        (build_pt_dot_from_ptl A init full_word ptl ptlz)
  | _, _, ptl, .Non_terminal_pt_ptlz ptz => by
      simp only [build_pt_dot_from_ptl, ptlz_cost, ptd_cost]
  | _, _, ptl, .Cons_ptl_ptlz pt ptlz => by
      have hpt := ptd_cost_build_from_pt A init full_word pt
        (.Cons_ptl_ptz ptl ptlz)
      simp only [build_pt_dot_from_ptl]
      simp only [ptz_cost, ptlz_cost] at *
      omega

/-! ## `next_ptd` behaves well w.r.t. semantics and cost -/

/-- Semantic-preservation part of Coq's `sem_next_ptd`, for the
    factored `next_ptd_aux`. -/
theorem sem_next_ptd_aux : ∀ {symb : G.symbol} {word : List G.token}
    (ptz : PtZipper A init full_word symb word)
    (pt : ParseTree G symb word),
    match next_ptd_aux A init full_word ptz pt with
    | none => True
    | some ptd' =>
        ptz_sem A init full_word ptz (pt_sem pt) =
          ptd_sem A init full_word ptd'
  | _, _, .Top_ptz, _ => by
      show True
      trivial
  | _, _, .Cons_ptl_ptz ptl ptlz, pt => by
      show ptz_sem A init full_word (.Cons_ptl_ptz ptl ptlz) (pt_sem pt) =
        ptd_sem A init full_word
          (build_pt_dot_from_ptl A init full_word (.Cons_ptl ptl pt) ptlz)
      rw [← sem_build_from_ptl A init full_word (.Cons_ptl ptl pt) ptlz]
      simp only [ptz_sem, ptl_sem]

/-- `Interpreter_complete.sem_next_ptd`. -/
theorem sem_next_ptd (ptd : PtDot A init full_word) :
    match next_ptd A init full_word ptd with
    | none => True
    | some ptd' =>
        ptd_sem A init full_word ptd = ptd_sem A init full_word ptd' := by
  cases ptd with
  | Reduce_ptd ptl ptz =>
      have h := sem_next_ptd_aux A init full_word ptz
        (.Non_terminal_pt _ ptl)
      rcases haux : next_ptd_aux A init full_word ptz
        (.Non_terminal_pt _ ptl) with _ | ptd'
      · have hval : next_ptd A init full_word (.Reduce_ptd ptl ptz) =
            none := haux
        rw [hval]
        exact True.intro
      · rw [haux] at h
        have h' : ptz_sem A init full_word ptz
            (pt_sem (.Non_terminal_pt _ ptl)) =
            ptd_sem A init full_word ptd' := h
        have hval : next_ptd A init full_word (.Reduce_ptd ptl ptz) =
            some ptd' := haux
        rw [hval]
        show ptd_sem A init full_word (.Reduce_ptd ptl ptz) =
          ptd_sem A init full_word ptd'
        simp only [pt_sem] at h'
        simp only [ptd_sem]
        exact h'
  | Shift_ptd tok ptl ptlz =>
      show ptd_sem A init full_word (.Shift_ptd tok ptl ptlz) =
        ptd_sem A init full_word (build_pt_dot_from_ptl A init full_word
          (.Cons_ptl ptl (.Terminal_pt tok)) ptlz)
      rw [← sem_build_from_ptl A init full_word
        (.Cons_ptl ptl (.Terminal_pt tok)) ptlz]
      simp only [ptd_sem, ptl_sem, pt_sem]

/-- `Interpreter_complete.sem_next_ptd_iter`. -/
theorem sem_next_ptd_iter (ptd : PtDot A init full_word)
    (log_n_steps : Nat) :
    match next_ptd_iter A init full_word ptd log_n_steps with
    | none => True
    | some ptd' =>
        ptd_sem A init full_word ptd = ptd_sem A init full_word ptd' := by
  induction log_n_steps generalizing ptd with
  | zero => exact sem_next_ptd A init full_word ptd
  | succ n ih =>
      rcases h : next_ptd_iter A init full_word ptd n with _ | ptd'
      · have hval : next_ptd_iter A init full_word ptd (n + 1) = none := by
          simp only [next_ptd_iter, h]
        rw [hval]
        exact True.intro
      · have hval : next_ptd_iter A init full_word ptd (n + 1) =
            next_ptd_iter A init full_word ptd' n := by
          simp only [next_ptd_iter, h]
        have ih1 : ptd_sem A init full_word ptd =
            ptd_sem A init full_word ptd' := by
          have hh := ih ptd
          rw [h] at hh
          exact hh
        rw [hval]
        have ih2 := ih ptd'
        rcases h2 : next_ptd_iter A init full_word ptd' n with _ | ptd''
        · exact True.intro
        · rw [h2] at ih2
          have ih2' : ptd_sem A init full_word ptd' =
              ptd_sem A init full_word ptd'' := ih2
          exact ih1.trans ih2'

/-- Cost part of Coq's `next_ptd_cost`, for the factored
    `next_ptd_aux`. -/
theorem next_ptd_aux_cost : ∀ {symb : G.symbol} {word : List G.token}
    (ptz : PtZipper A init full_word symb word)
    (pt : ParseTree G symb word),
    match next_ptd_aux A init full_word ptz pt with
    | none => ptz_cost A init full_word ptz = 0
    | some ptd' =>
        ptz_cost A init full_word ptz =
          ptd_cost A init full_word ptd' + 1
  | _, _, .Top_ptz, _ => by
      show ptz_cost A init full_word .Top_ptz = 0
      simp only [ptz_cost]
  | _, _, .Cons_ptl_ptz ptl ptlz, pt => by
      show ptz_cost A init full_word (.Cons_ptl_ptz ptl ptlz) =
        ptd_cost A init full_word (build_pt_dot_from_ptl A init full_word
          (.Cons_ptl ptl pt) ptlz) + 1
      have h := ptd_cost_build_from_ptl A init full_word
        (.Cons_ptl ptl pt) ptlz
      simp only [ptz_cost]
      omega

/-- `Interpreter_complete.next_ptd_cost`. -/
theorem next_ptd_cost (ptd : PtDot A init full_word) :
    match next_ptd A init full_word ptd with
    | none => ptd_cost A init full_word ptd = 0
    | some ptd' =>
        ptd_cost A init full_word ptd =
          ptd_cost A init full_word ptd' + 1 := by
  cases ptd with
  | Reduce_ptd ptl ptz =>
      have h := next_ptd_aux_cost A init full_word ptz
        (.Non_terminal_pt _ ptl)
      rcases haux : next_ptd_aux A init full_word ptz
        (.Non_terminal_pt _ ptl) with _ | ptd'
      · rw [haux] at h
        have h' : ptz_cost A init full_word ptz = 0 := h
        have hval : next_ptd A init full_word (.Reduce_ptd ptl ptz) =
            none := haux
        rw [hval]
        show ptd_cost A init full_word (.Reduce_ptd ptl ptz) = 0
        simp only [ptd_cost]
        exact h'
      · rw [haux] at h
        have h' : ptz_cost A init full_word ptz =
            ptd_cost A init full_word ptd' + 1 := h
        have hval : next_ptd A init full_word (.Reduce_ptd ptl ptz) =
            some ptd' := haux
        rw [hval]
        show ptd_cost A init full_word (.Reduce_ptd ptl ptz) =
          ptd_cost A init full_word ptd' + 1
        simp only [ptd_cost]
        exact h'
  | Shift_ptd tok ptl ptlz =>
      show ptd_cost A init full_word (.Shift_ptd tok ptl ptlz) =
        ptd_cost A init full_word (build_pt_dot_from_ptl A init full_word
          (.Cons_ptl ptl (.Terminal_pt tok)) ptlz) + 1
      have h := ptd_cost_build_from_ptl A init full_word
        (.Cons_ptl ptl (.Terminal_pt tok)) ptlz
      simp only [ptd_cost] at h ⊢
      omega

/-- `Interpreter_complete.next_ptd_iter_cost`. -/
theorem next_ptd_iter_cost (ptd : PtDot A init full_word)
    (log_n_steps : Nat) :
    match next_ptd_iter A init full_word ptd log_n_steps with
    | none => ptd_cost A init full_word ptd < 2 ^ log_n_steps
    | some ptd' =>
        ptd_cost A init full_word ptd =
          2 ^ log_n_steps + ptd_cost A init full_word ptd' := by
  induction log_n_steps generalizing ptd with
  | zero =>
      have h := next_ptd_cost A init full_word ptd
      have hp : (2 : Nat) ^ 0 = 1 := rfl
      rcases hn : next_ptd A init full_word ptd with _ | ptd'
      · rw [hn] at h
        have h' : ptd_cost A init full_word ptd = 0 := h
        have hval : next_ptd_iter A init full_word ptd 0 = none := hn
        rw [hval]
        show ptd_cost A init full_word ptd < 2 ^ 0
        omega
      · rw [hn] at h
        have h' : ptd_cost A init full_word ptd =
            ptd_cost A init full_word ptd' + 1 := h
        have hval : next_ptd_iter A init full_word ptd 0 = some ptd' := hn
        rw [hval]
        show ptd_cost A init full_word ptd =
          2 ^ 0 + ptd_cost A init full_word ptd'
        omega
  | succ n ih =>
      have h2 : (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]
        omega
      rcases h : next_ptd_iter A init full_word ptd n with _ | ptd'
      · have ih1 : ptd_cost A init full_word ptd < 2 ^ n := by
          have hh := ih ptd
          rw [h] at hh
          exact hh
        have hval : next_ptd_iter A init full_word ptd (n + 1) = none := by
          simp only [next_ptd_iter, h]
        rw [hval]
        show ptd_cost A init full_word ptd < 2 ^ (n + 1)
        omega
      · have ih1 : ptd_cost A init full_word ptd =
            2 ^ n + ptd_cost A init full_word ptd' := by
          have hh := ih ptd
          rw [h] at hh
          exact hh
        have hval : next_ptd_iter A init full_word ptd (n + 1) =
            next_ptd_iter A init full_word ptd' n := by
          simp only [next_ptd_iter, h]
        rw [hval]
        rcases hb : next_ptd_iter A init full_word ptd' n with _ | ptd''
        · have ih2 : ptd_cost A init full_word ptd' < 2 ^ n := by
            have hh := ih ptd'
            rw [hb] at hh
            exact hh
          show ptd_cost A init full_word ptd < 2 ^ (n + 1)
          omega
        · have ih2 : ptd_cost A init full_word ptd' =
              2 ^ n + ptd_cost A init full_word ptd'' := by
            have hh := ih ptd'
            rw [hb] at hh
            exact hh
          show ptd_cost A init full_word ptd =
            2 ^ (n + 1) + ptd_cost A init full_word ptd''
          omega


/-! ## The build functions behave well w.r.t. stack compatibility -/

/-- The inline `assert` of Coq's `ptd_stack_compat_build_from_pt`
    (Non_terminal case): a state compatible with a zipper whose hole
    is `NT nt` has the item `prod → .rhs` for every production of
    `nt`, with the current input's first token as lookahead.  Stated
    over a *variable* `nt` so that `ptz` can be destructed. -/
theorem non_terminal_future (hc : Validator_complete.complete A) :
    ∀ {nt : G.nonterminal} {word : List G.token}
      (ptz : PtZipper A init full_word (.NT nt) word) (stk : stack A),
      ptz_stack_compat A init full_word buffer_end stk ptz →
      ∀ prod : G.production, G.prod_lhs prod = nt →
      state_has_future A (state_of_stack A init stk) prod
        ((G.prod_rhs_rev prod).reverse)
        (G.token_term (ptz_buffer A init full_word buffer_end ptz).head)
  | _, _, .Top_ptz, stk, hstk, prod, hlhs => by
      have hstk' : stk = [] := hstk
      subst hstk'
      exact start_future' A hc init prod hlhs _
  | _, _, .Cons_ptl_ptz ptl0 ptlz0, stk, hstk, prod, hlhs => by
      obtain ⟨stk0, hfut, _, _⟩ := hstk
      have hclosed :=
        non_terminal_closed' A hc _ _ _ _ hfut prod hlhs
      simp only [ptz_buffer]
      rcases ptlz_future_first A init full_word buffer_end
          (nullable_stable' A hc) (first_stable' A hc) ptlz0 with
        hfirst | ⟨heq, hnull⟩
      · exact hclosed.2 _ hfirst
      · have h1 := hclosed.1
        rw [hnull] at h1
        simp only [if_true] at h1
        rw [← heq] at h1
        exact h1

mutual
/-- `Interpreter_complete.ptd_stack_compat_build_from_pt`. -/
theorem ptd_stack_compat_build_from_pt
    (hc : Validator_complete.complete A) :
    ∀ {symb : G.symbol} {word : List G.token}
      (pt : ParseTree G symb word)
      (ptz : PtZipper A init full_word symb word) (stk : stack A),
      ptz_stack_compat A init full_word buffer_end stk ptz →
      ptd_stack_compat A init full_word buffer_end
        (build_pt_dot_from_pt A init full_word pt ptz) stk
  | _, _, .Terminal_pt tok, .Cons_ptl_ptz ptl ptlz, stk, hstk => by
      simp only [build_pt_dot_from_pt]
      exact hstk
  | _, _, .Non_terminal_pt prod ptl, ptz, stk, hstk => by
      have hfut := non_terminal_future A init full_word buffer_end hc
        ptz stk hstk prod rfl
      simp only [build_pt_dot_from_pt]
      split
      · rename_i heq
        refine ⟨stk, ?_, ptl_isnotnil_none_compat A ptl heq stk, hstk⟩
        have hsymbs := ptl_isnotnil_none_symbs ptl heq
        rw [hsymbs] at hfut
        simpa using hfut
      · rename_i hnn _
        apply ptd_stack_compat_build_from_pt_rec hc ptl hnn.down
          (.Non_terminal_pt_ptlz ptz) stk
        · exact hstk
        · simp only [ptlz_prod, ptlz_lookahead]
          exact hfut

/-- `Interpreter_complete.ptd_stack_compat_build_from_pt_rec`. -/
theorem ptd_stack_compat_build_from_pt_rec
    (hc : Validator_complete.complete A) :
    ∀ {symbs : List G.symbol} {word : List G.token}
      (ptl : ParseTreeList G symbs word) (hnn : NonNil symbs)
      (ptlz : PtlZipper A init full_word symbs word) (stk : stack A),
      ptlz_stack_compat A init full_word buffer_end stk ptlz →
      state_has_future A (state_of_stack A init stk)
        (ptlz_prod A init full_word ptlz)
        ((G.prod_rhs_rev (ptlz_prod A init full_word ptlz)).reverse)
        (ptlz_lookahead A init full_word buffer_end ptlz) →
      ptd_stack_compat A init full_word buffer_end
        (build_pt_dot_from_pt_rec A init full_word ptl hnn ptlz) stk
  | _, _, .Nil_ptl, hnn, _, _, _, _ => hnn.elim
  | _, _, .Cons_ptl .Nil_ptl pt, _, ptlz, stk, hstk, hfut => by
      simp only [build_pt_dot_from_pt_rec]
      apply ptd_stack_compat_build_from_pt hc pt
        (.Cons_ptl_ptz .Nil_ptl ptlz) stk
      refine ⟨stk, ?_, ?_, hstk⟩
      · have hp := ptlz_future_ptlz_prod A init full_word ptlz
        rw [← hp] at hfut
        simpa using hfut
      · simp only [ptl_stack_compat]
  | _, _, .Cons_ptl (.Cons_ptl ptl' pt') pt, _, ptlz, stk, hstk,
      hfut => by
      simp only [build_pt_dot_from_pt_rec]
      apply ptd_stack_compat_build_from_pt_rec hc (.Cons_ptl ptl' pt')
        True.intro (.Cons_ptl_ptlz pt ptlz) stk
      · exact hstk
      · simp only [ptlz_prod, ptlz_lookahead]
        exact hfut
end

/-- `Interpreter_complete.ptd_stack_compat_build_from_ptl`. -/
theorem ptd_stack_compat_build_from_ptl
    (hc : Validator_complete.complete A) :
    ∀ {symbs : List G.symbol} {word : List G.token}
      (ptl : ParseTreeList G symbs word)
      (ptlz : PtlZipper A init full_word symbs word)
      (stk stk0 : stack A),
      ptlz_stack_compat A init full_word buffer_end stk0 ptlz →
      ptl_stack_compat A stk0 ptl stk →
      state_has_future A (state_of_stack A init stk)
        (ptlz_prod A init full_word ptlz)
        (ptlz_future A init full_word ptlz)
        (ptlz_lookahead A init full_word buffer_end ptlz) →
      ptd_stack_compat A init full_word buffer_end
        (build_pt_dot_from_ptl A init full_word ptl ptlz) stk
  | _, _, ptl, .Non_terminal_pt_ptlz ptz, stk, stk0, hstk0, hstk,
      hfut => by
      simp only [build_pt_dot_from_ptl]
      simp only [ptlz_prod, ptlz_future, ptlz_lookahead] at hfut
      exact ⟨stk0, hfut, hstk, hstk0⟩
  | _, _, ptl, .Cons_ptl_ptlz pt ptlz, stk, stk0, hstk0, hstk,
      hfut => by
      simp only [build_pt_dot_from_ptl]
      apply ptd_stack_compat_build_from_pt A init full_word buffer_end
        hc pt (.Cons_ptl_ptz ptl ptlz) stk
      simp only [ptlz_prod, ptlz_future, ptlz_lookahead] at hfut
      exact ⟨stk0, hfut, hstk, hstk0⟩


/-! ## The invariant is preserved by each step; each step follows
    `next_ptd` -/

/-- The `goto_table = some` half of the case analysis inside Coq's
    `reduce_step_next_ptd`, stated over a *variable* nonterminal `nt`
    so that `ptz` can be destructed (its hole is `NT (prod_lhs prod)`
    at the call site, which is not a variable). -/
theorem next_ptd_aux_some (hc : Validator_complete.complete A) :
    ∀ {nt : G.nonterminal} {word : List G.token}
      (ptz : PtZipper A init full_word (.NT nt) word)
      (pt : ParseTree G (.NT nt) word) (stk0 : stack A)
      (s : {s : A.noninitstate //
        (Symbol.NT nt : G.symbol) = A.last_symb_of_non_init_state s}),
      A.goto_table (state_of_stack A init stk0) nt = some s →
      ptz_stack_compat A init full_word buffer_end stk0 ptz →
      match next_ptd_aux A init full_word ptz pt with
      | none => False
      | some ptd =>
          ptd_buffer A init full_word buffer_end ptd =
            ptz_buffer A init full_word buffer_end ptz ∧
          ∀ sem : G.symbol_semantic_type (.NT nt),
            sem = pt_sem pt →
            ∀ e : (Symbol.NT nt : G.symbol) =
                A.last_symb_of_non_init_state s.val,
            ptd_stack_compat A init full_word buffer_end ptd
              (⟨s.val, cast (congrArg G.symbol_semantic_type e) sem⟩ :: stk0)
  | _, _, .Top_ptz, pt, stk0, s, hgoto, hstk0 => by
      have hstk0' : stk0 = [] := hstk0
      subst hstk0'
      have hsg := start_goto' A hc init
      simp only [state_of_stack] at hgoto
      rw [hgoto] at hsg
      exact hsg
  | _, _, .Cons_ptl_ptz ptl' ptlz, pt, stk0, s, hgoto, hstk0 => by
      obtain ⟨stk0', hfut, hpl, hz⟩ := hstk0
      rename_i nt _ _ _
      have hgf : (match A.goto_table (state_of_stack A init stk0) nt with
          | some s2 =>
              state_has_future A (.Ninit s2.val)
                (ptlz_prod A init full_word ptlz)
                (ptlz_future A init full_word ptlz)
                (ptlz_lookahead A init full_word buffer_end ptlz)
          | none => False) := non_terminal_goto' A hc _ _ _ _ hfut
      rw [hgoto] at hgf
      have hfinal : state_has_future A (.Ninit s.val)
          (ptlz_prod A init full_word ptlz)
          (ptlz_future A init full_word ptlz)
          (ptlz_lookahead A init full_word buffer_end ptlz) := hgf
      show ptd_buffer A init full_word buffer_end
            (build_pt_dot_from_ptl A init full_word (.Cons_ptl ptl' pt) ptlz) =
          ptz_buffer A init full_word buffer_end (.Cons_ptl_ptz ptl' ptlz) ∧ _
      constructor
      · rw [← ptd_buffer_build_from_ptl A init full_word buffer_end
          (.Cons_ptl ptl' pt) ptlz]
        simp only [ptz_buffer]
      · intro sem hsem e
        apply ptd_stack_compat_build_from_ptl A init full_word buffer_end hc
          (.Cons_ptl ptl' pt) ptlz _ stk0' hz
        · exact ⟨hpl, e, by rw [hsem]⟩
        · exact hfinal

/-- The `goto_table = none` half of the case analysis inside Coq's
    `reduce_step_next_ptd`. -/
theorem next_ptd_aux_none (hc : Validator_complete.complete A) :
    ∀ {nt : G.nonterminal} {word : List G.token}
      (ptz : PtZipper A init full_word (.NT nt) word)
      (pt : ParseTree G (.NT nt) word) (stk0 : stack A),
      A.goto_table (state_of_stack A init stk0) nt = none →
      ptz_stack_compat A init full_word buffer_end stk0 ptz →
      match next_ptd_aux A init full_word ptz pt with
      | none =>
          ∀ (sem : G.symbol_semantic_type (.NT nt))
            (e : (Symbol.NT nt : G.symbol) = .NT (A.start_nt init)),
            cast (congrArg G.symbol_semantic_type e) sem =
              ptz_sem A init full_word ptz sem ∧
            ptz_buffer A init full_word buffer_end ptz = buffer_end
      | some _ => False
  | _, _, .Top_ptz, pt, stk0, hgoto, hstk0 => by
      intro sem e
      constructor
      · simp only [ptz_sem]
        exact cast_eq _ _
      · simp only [ptz_buffer]
  | _, _, .Cons_ptl_ptz ptl' ptlz, pt, stk0, hgoto, hstk0 => by
      obtain ⟨stk0', hfut, hpl, hz⟩ := hstk0
      rename_i nt _ _ _
      have hgf : (match A.goto_table (state_of_stack A init stk0) nt with
          | some s2 =>
              state_has_future A (.Ninit s2.val)
                (ptlz_prod A init full_word ptlz)
                (ptlz_future A init full_word ptlz)
                (ptlz_lookahead A init full_word buffer_end ptlz)
          | none => False) := non_terminal_goto' A hc _ _ _ _ hfut
      rw [hgoto] at hgf
      exact hgf

/-- `reduce_step_cont` only depends on its stack/semantic arguments up
    to propositional equality (the `Hval` thunks are proofs). -/
theorem reduce_step_cont_irrel {prod : G.production} {buffer : Buffer G}
    {stk0 stk0' : stack A} (h1 : stk0 = stk0')
    {sem0 sem0' : G.symbol_semantic_type (.NT (G.prod_lhs prod))}
    (h2 : sem0 = sem0') {Hval Hval'} :
    reduce_step_cont A init prod buffer stk0 sem0 Hval =
      reduce_step_cont A init prod buffer stk0' sem0' Hval' := by
  cases h1
  cases h2
  rfl

/-- The goto-or-accept part of Coq's `reduce_step_next_ptd`, stated
    against `reduce_step_cont` (see `Interpreter.lean`'s factoring). -/
theorem reduce_step_cont_next_ptd (hc : Validator_complete.complete A)
    {prod : G.production} {word : List G.token}
    (ptl : ParseTreeList G (G.prod_rhs_rev prod) word)
    (ptz : PtZipper A init full_word (.NT (G.prod_lhs prod)) word)
    (stk0 : stack A) {Hval}
    (hstk0 : ptz_stack_compat A init full_word buffer_end stk0 ptz) :
    match next_ptd_aux A init full_word ptz (.Non_terminal_pt prod ptl) with
    | none =>
        reduce_step_cont A init prod
            (ptz_buffer A init full_word buffer_end ptz) stk0
            (ptl_sem ptl (G.prod_action prod)) Hval =
          .Accept_sr (ptd_sem A init full_word (.Reduce_ptd ptl ptz))
            buffer_end
    | some ptd =>
        ∃ stk' : stack A,
          reduce_step_cont A init prod
              (ptz_buffer A init full_word buffer_end ptz) stk0
              (ptl_sem ptl (G.prod_action prod)) Hval =
            .Progress_sr stk' (ptd_buffer A init full_word buffer_end ptd) ∧
          ptd_stack_compat A init full_word buffer_end ptd stk' := by
  rcases hgoto : A.goto_table (state_of_stack A init stk0) (G.prod_lhs prod)
    with _ | s
  · have haux := next_ptd_aux_none A init full_word buffer_end hc ptz
      (.Non_terminal_pt prod ptl) stk0 hgoto hstk0
    revert haux
    generalize next_ptd_aux A init full_word ptz (.Non_terminal_pt prod ptl)
      = o
    cases o with
    | some ptd => exact fun haux => haux.elim
    | none =>
        intro haux
        show reduce_step_cont A init prod
            (ptz_buffer A init full_word buffer_end ptz) stk0
            (ptl_sem ptl (G.prod_action prod)) Hval =
          .Accept_sr (ptd_sem A init full_word (.Reduce_ptd ptl ptz))
            buffer_end
        unfold reduce_step_cont
        split
        · rename_i s' hgoto'
          rw [hgoto] at hgoto'
          exact absurd hgoto' (by simp)
        · rename_i hgoto'
          obtain ⟨hcast, hbuf⟩ := haux (ptl_sem ptl (G.prod_action prod))
            (reduce_step_accept_symbol_eq A init stk0 (Hval True.intro hgoto))
          rw [hcast, hbuf]
          simp only [ptd_sem]
  · have haux := next_ptd_aux_some A init full_word buffer_end hc ptz
      (.Non_terminal_pt prod ptl) stk0 s hgoto hstk0
    revert haux
    generalize next_ptd_aux A init full_word ptz (.Non_terminal_pt prod ptl)
      = o
    cases o with
    | none => exact fun haux => haux.elim
    | some ptd =>
        rintro ⟨hbuf, hcompat⟩
        show ∃ stk' : stack A,
          reduce_step_cont A init prod
              (ptz_buffer A init full_word buffer_end ptz) stk0
              (ptl_sem ptl (G.prod_action prod)) Hval =
            .Progress_sr stk' (ptd_buffer A init full_word buffer_end ptd) ∧
          ptd_stack_compat A init full_word buffer_end ptd stk'
        refine ⟨⟨s.val, cast (congrArg G.symbol_semantic_type s.property)
          (ptl_sem ptl (G.prod_action prod))⟩ :: stk0, ?_, ?_⟩
        · unfold reduce_step_cont
          split
          · rename_i s' hgoto'
            rw [hgoto] at hgoto'
            injection hgoto' with h
            subst h
            rw [hbuf]
          · rename_i hgoto'
            rw [hgoto] at hgoto'
            exact absurd hgoto' (by simp)
        · exact hcompat (ptl_sem ptl (G.prod_action prod))
            (by simp only [pt_sem]) s.property


/-- `Interpreter_complete.reduce_step_next_ptd`. -/
theorem reduce_step_next_ptd (hc : Validator_complete.complete A)
    {prod : G.production} {word : List G.token}
    (ptl : ParseTreeList G (G.prod_rhs_rev prod) word)
    (ptz : PtZipper A init full_word (.NT (G.prod_lhs prod)) word)
    (stk : stack A) {Hval Hi}
    (hcompat : ptd_stack_compat A init full_word buffer_end
      (.Reduce_ptd ptl ptz) stk) :
    match next_ptd A init full_word (.Reduce_ptd ptl ptz) with
    | none =>
        reduce_step A init stk prod
            (ptz_buffer A init full_word buffer_end ptz) Hval Hi =
          .Accept_sr (ptd_sem A init full_word (.Reduce_ptd ptl ptz))
            buffer_end
    | some ptd =>
        ∃ stk' : stack A,
          reduce_step A init stk prod
              (ptz_buffer A init full_word buffer_end ptz) Hval Hi =
            .Progress_sr stk' (ptd_buffer A init full_word buffer_end ptd) ∧
          ptd_stack_compat A init full_word buffer_end ptd stk' := by
  obtain ⟨stk0, hfut, hpl, hz⟩ := hcompat
  have hspec := pop_stack_compat_pop_spec A ptl stk stk0 (G.prod_action prod)
    hpl
  have hpop := pop_eq_of_pop_spec A hspec
    (fun _ => reduce_step_subproof0 A init (Hval True.intro) (Hi True.intro))
  have h1 : (pop A (G.prod_rhs_rev prod) stk
      (fun _ => reduce_step_subproof0 A init (Hval True.intro)
        (Hi True.intro))
      (G.prod_action prod)).1 = stk0 := by rw [hpop]
  have h2 : (pop A (G.prod_rhs_rev prod) stk
      (fun _ => reduce_step_subproof0 A init (Hval True.intro)
        (Hi True.intro))
      (G.prod_action prod)).2 = ptl_sem ptl (G.prod_action prod) := by
    rw [hpop]
  have hvalid := pop_state_valid A init (G.prod_rhs_rev prod) stk
    (fun _ => reduce_step_subproof0 A init (Hval True.intro) (Hi True.intro))
    (G.prod_action prod) _ ((Hi True.intro).prefix_state A init)
  rw [h1] at hvalid
  have HV : thunkP
      (A.goto_table (state_of_stack A init stk0) (G.prod_lhs prod) = none →
        match state_of_stack A init stk0 with
        | .Init i => G.prod_lhs prod = A.start_nt i
        | .Ninit _ => False) :=
    fun _ hgoto =>
      reduce_step_subproof2 A init stk0 (Hval True.intro) hvalid hgoto
  have hstep : reduce_step A init stk prod
      (ptz_buffer A init full_word buffer_end ptz) Hval Hi =
      reduce_step_cont A init prod
        (ptz_buffer A init full_word buffer_end ptz) stk0
        (ptl_sem ptl (G.prod_action prod)) HV := by
    unfold reduce_step
    exact reduce_step_cont_irrel A init h1 h2
  have hcont := reduce_step_cont_next_ptd A init full_word buffer_end hc
    ptl ptz stk0 (Hval := HV) hz
  simp only [next_ptd]
  simp only [← hstep] at hcont
  exact hcont

/-- `step` reduces to `reduce_step` on a default-reduce action (the
    first arm of Coq's `step_next_ptd` case analysis, as an equation
    usable under binders). -/
theorem step_eq_default {stk : stack A} {buffer : Buffer G} {Hi}
    {p : G.production}
    (hact : A.action_table (state_of_stack A init stk) =
      .Default_reduce_act p) (Hv) :
    step A hsafe init stk buffer Hi = reduce_step A init stk p buffer Hv Hi
    := by
  unfold step
  split
  · rename_i p' hact2
    rw [hact] at hact2
    injection hact2 with h
    subst h
    rfl
  · rename_i awt hact2
    rw [hact] at hact2
    injection hact2

/-- `step` on a shift action. -/
theorem step_eq_shift {stk : stack A} {buffer : Buffer G} {Hi} {awt}
    (hact : A.action_table (state_of_stack A init stk) =
      .Lookahead_act awt)
    {st : A.noninitstate}
    {e : (Symbol.T (G.token_term buffer.head) : G.symbol) =
      A.last_symb_of_non_init_state st}
    (hawt : awt (G.token_term buffer.head) = .Shift_act st e) :
    step A hsafe init stk buffer Hi =
      .Progress_sr
        (⟨st, cast (congrArg G.symbol_semantic_type e)
          (G.token_sem buffer.head)⟩ :: stk)
        buffer.tail := by
  unfold step
  split
  · rename_i p' hact2
    rw [hact] at hact2
    injection hact2
  · rename_i awt' hact2
    rw [hact] at hact2
    injection hact2 with h
    subst h
    split
    · rename_i st' e' hawt2
      rw [hawt] at hawt2
      injection hawt2 with h1
      subst h1
      rfl
    · rename_i p' hawt2
      rw [hawt] at hawt2
      injection hawt2
    · rename_i hawt2
      rw [hawt] at hawt2
      injection hawt2

/-- `step` reduces to `reduce_step` on a lookahead-reduce action. -/
theorem step_eq_reduce_look {stk : stack A} {buffer : Buffer G} {Hi} {awt}
    (hact : A.action_table (state_of_stack A init stk) =
      .Lookahead_act awt) {p : G.production}
    (hawt : awt (G.token_term buffer.head) = .Reduce_act p) (Hv) :
    step A hsafe init stk buffer Hi = reduce_step A init stk p buffer Hv Hi
    := by
  unfold step
  split
  · rename_i p' hact2
    rw [hact] at hact2
    injection hact2
  · rename_i awt' hact2
    rw [hact] at hact2
    injection hact2 with h
    subst h
    split
    · rename_i st' e' hawt2
      rw [hawt] at hawt2
      injection hawt2
    · rename_i p' hawt2
      rw [hawt] at hawt2
      injection hawt2 with h
      subst h
      rfl
    · rename_i hawt2
      rw [hawt] at hawt2
      injection hawt2


/-- `Interpreter_complete.step_next_ptd`. -/
theorem step_next_ptd (hc : Validator_complete.complete A)
    (ptd : PtDot A init full_word) (stk : stack A) {Hi}
    (hcompat : ptd_stack_compat A init full_word buffer_end ptd stk) :
    match next_ptd A init full_word ptd with
    | none =>
        step A hsafe init stk (ptd_buffer A init full_word buffer_end ptd)
            Hi =
          .Accept_sr (ptd_sem A init full_word ptd) buffer_end
    | some ptd' =>
        ∃ stk' : stack A,
          step A hsafe init stk (ptd_buffer A init full_word buffer_end ptd)
              Hi =
            .Progress_sr stk' (ptd_buffer A init full_word buffer_end ptd') ∧
          ptd_stack_compat A init full_word buffer_end ptd' stk' := by
  cases ptd with
  | Reduce_ptd ptl ptz =>
      rename_i prod word
      obtain ⟨stk0, hfut, hpl, hz⟩ := hcompat
      have hred0 : ptd_stack_compat A init full_word buffer_end
          (.Reduce_ptd ptl ptz) stk := ⟨stk0, hfut, hpl, hz⟩
      have hact0 := end_reduce' A hc _ _ _ _ hfut
      show match next_ptd A init full_word (.Reduce_ptd ptl ptz) with
        | none =>
            step A hsafe init stk
                (ptz_buffer A init full_word buffer_end ptz) Hi =
              .Accept_sr (ptd_sem A init full_word (.Reduce_ptd ptl ptz))
                buffer_end
        | some ptd' =>
            ∃ stk' : stack A,
              step A hsafe init stk
                  (ptz_buffer A init full_word buffer_end ptz) Hi =
                .Progress_sr stk'
                  (ptd_buffer A init full_word buffer_end ptd') ∧
              ptd_stack_compat A init full_word buffer_end ptd' stk'
      rcases hact2 : A.action_table (state_of_stack A init stk) with p | awt
      · rw [hact2] at hact0
        simp at hact0
        subst hact0
        have hred := reduce_step_next_ptd A init full_word buffer_end hc
          ptl ptz stk
          (Hval := fun _ =>
            valid_for_reduce_of_default A (safe_reduce_ok A hsafe) hact2)
          (Hi := Hi) hred0
        have heq := step_eq_default A hsafe init
          (buffer := ptz_buffer A init full_word buffer_end ptz)
          (Hi := Hi) hact2
          (fun _ =>
            valid_for_reduce_of_default A (safe_reduce_ok A hsafe) hact2)
        simp only [heq]
        exact hred
      · rw [hact2] at hact0
        simp at hact0
        cases hawt2 : awt (G.token_term
            (ptz_buffer A init full_word buffer_end ptz).head) with
        | Shift_act st e =>
            rw [hawt2] at hact0
            simp at hact0
        | Reduce_act p =>
            rw [hawt2] at hact0
            simp at hact0
            subst hact0
            have hred := reduce_step_next_ptd A init full_word buffer_end hc
              ptl ptz stk
              (Hval := fun _ =>
                valid_for_reduce_of_lookahead A (safe_reduce_ok A hsafe)
                  hact2 hawt2)
              (Hi := Hi) hred0
            have heq := step_eq_reduce_look A hsafe init
              (buffer := ptz_buffer A init full_word buffer_end ptz)
              (Hi := Hi) hact2 hawt2
              (fun _ =>
                valid_for_reduce_of_lookahead A (safe_reduce_ok A hsafe)
                  hact2 hawt2)
            simp only [heq]
            exact hred
        | Fail_act =>
            rw [hawt2] at hact0
            simp at hact0
  | Shift_ptd tok ptl ptlz =>
      obtain ⟨stk0, hfut, hpl, hz⟩ := hcompat
      have hact0 := terminal_shift' A hc _ _ _ _ hfut
      simp at hact0
      show ∃ stk' : stack A,
          step A hsafe init stk
              (Buffer.cons tok (ptlz_buffer A init full_word buffer_end ptlz))
              Hi =
            .Progress_sr stk'
              (ptd_buffer A init full_word buffer_end
                (build_pt_dot_from_ptl A init full_word
                  (.Cons_ptl ptl (.Terminal_pt tok)) ptlz)) ∧
          ptd_stack_compat A init full_word buffer_end
            (build_pt_dot_from_ptl A init full_word
              (.Cons_ptl ptl (.Terminal_pt tok)) ptlz) stk'
      rcases hact2 : A.action_table (state_of_stack A init stk) with p | awt
      · rw [hact2] at hact0
        simp at hact0
      · rw [hact2] at hact0
        simp at hact0
        cases hawt2 : awt (G.token_term tok) with
        | Shift_act st e =>
            rw [hawt2] at hact0
            simp at hact0
            have heq := step_eq_shift A hsafe init
              (buffer := Buffer.cons tok
                (ptlz_buffer A init full_word buffer_end ptlz))
              (Hi := Hi) hact2 (st := st) (e := e) hawt2
            refine ⟨⟨st, cast (congrArg G.symbol_semantic_type e)
              (G.token_sem tok)⟩ :: stk, ?_, ?_⟩
            · rw [heq]
              rw [← ptd_buffer_build_from_ptl A init full_word buffer_end
                (.Cons_ptl ptl (.Terminal_pt tok)) ptlz]
              simp only [Buffer.head_cons, Buffer.tail_cons]
            · apply ptd_stack_compat_build_from_ptl A init full_word
                buffer_end hc (.Cons_ptl ptl (.Terminal_pt tok)) ptlz _
                stk0 hz
              · exact ⟨hpl, e, by simp only [pt_sem]⟩
              · exact hact0
        | Reduce_act p =>
            rw [hawt2] at hact0
            simp at hact0
        | Fail_act =>
            rw [hawt2] at hact0
            simp at hact0


/-- `Interpreter_complete.parse_fix_next_ptd_iter`. -/
theorem parse_fix_next_ptd_iter (hc : Validator_complete.complete A)
    (ptd : PtDot A init full_word) (stk : stack A) (log_n_steps : Nat) {Hi}
    (hcompat : ptd_stack_compat A init full_word buffer_end ptd stk) :
    match next_ptd_iter A init full_word ptd log_n_steps with
    | none =>
        (parse_fix A hsafe init stk
            (ptd_buffer A init full_word buffer_end ptd) log_n_steps
            Hi).val =
          .Accept_sr (ptd_sem A init full_word ptd) buffer_end
    | some ptd' =>
        ∃ stk' : stack A,
          (parse_fix A hsafe init stk
              (ptd_buffer A init full_word buffer_end ptd) log_n_steps
              Hi).val =
            .Progress_sr stk' (ptd_buffer A init full_word buffer_end ptd') ∧
          ptd_stack_compat A init full_word buffer_end ptd' stk' := by
  induction log_n_steps generalizing ptd stk Hi with
  | zero =>
      exact step_next_ptd A hsafe init full_word buffer_end hc ptd stk hcompat
  | succ n ih =>
      have ih1 := ih ptd stk (Hi := Hi) hcompat
      have hsem := sem_next_ptd_iter A init full_word ptd n
      rcases h : next_ptd_iter A init full_word ptd n with _ | ptd'
      · rw [h] at ih1
        have ih1' : (parse_fix A hsafe init stk
            (ptd_buffer A init full_word buffer_end ptd) n Hi).val =
            .Accept_sr (ptd_sem A init full_word ptd) buffer_end := ih1
        have hval : next_ptd_iter A init full_word ptd (n + 1) = none := by
          simp only [next_ptd_iter, h]
        rw [hval]
        show (parse_fix A hsafe init stk
            (ptd_buffer A init full_word buffer_end ptd) (n + 1) Hi).val =
          .Accept_sr (ptd_sem A init full_word ptd) buffer_end
        simp only [parse_fix]
        rcases hpf : parse_fix A hsafe init stk
          (ptd_buffer A init full_word buffer_end ptd) n Hi with ⟨sr, hsr⟩
        rw [hpf] at ih1'
        cases sr with
        | Fail_sr_full st tok => exact ih1'
        | Accept_sr sem buf => exact ih1'
        | Progress_sr stk2 buf2 =>
            exact absurd ih1' (by simp)
      · rw [h] at ih1
        obtain ⟨stk', hsr_eq, hcomp'⟩ := ih1
        rw [h] at hsem
        have hsem' : ptd_sem A init full_word ptd =
            ptd_sem A init full_word ptd' := hsem
        have hval : next_ptd_iter A init full_word ptd (n + 1) =
            next_ptd_iter A init full_word ptd' n := by
          simp only [next_ptd_iter, h]
        rw [hval, hsem']
        simp only [parse_fix]
        rcases hpf : parse_fix A hsafe init stk
          (ptd_buffer A init full_word buffer_end ptd) n Hi with ⟨sr, hsr⟩
        rw [hpf] at hsr_eq
        have hsr_eq' : sr = .Progress_sr stk'
            (ptd_buffer A init full_word buffer_end ptd') := hsr_eq
        subst hsr_eq'
        exact ih ptd' stk'
          (Hi := fun _ => hsr stk'
            (ptd_buffer A init full_word buffer_end ptd') rfl) hcomp'

/-- `Interpreter_complete.parse_complete` (the completeness theorem,
    for a fixed `init`/`full_word`/`buffer_end`/parse tree). -/
theorem parse_complete (hc : Validator_complete.complete A)
    (full_pt : ParseTree G (.NT (A.start_nt init)) full_word)
    (log_n_steps : Nat) :
    match parse A hsafe init (full_word ++ buffer_end) log_n_steps with
    | .Fail_pr_full _ _ => False
    | .Parsed_pr sem buff =>
        sem = pt_sem full_pt ∧ buff = buffer_end ∧
        pt_size full_pt ≤ 2 ^ log_n_steps
    | .Timeout_pr => 2 ^ log_n_steps < pt_size full_pt := by
  have hstk : ptd_stack_compat A init full_word buffer_end
      (build_pt_dot_from_pt A init full_word full_pt .Top_ptz) [] :=
    ptd_stack_compat_build_from_pt A init full_word buffer_end hc full_pt
      .Top_ptz [] rfl
  have hparse := parse_fix_next_ptd_iter A hsafe init full_word buffer_end
    hc (build_pt_dot_from_pt A init full_word full_pt .Top_ptz) []
    log_n_steps (Hi := fun _ => parse_subproof A init) hstk
  have hbuf : ptd_buffer A init full_word buffer_end
      (build_pt_dot_from_pt A init full_word full_pt .Top_ptz) =
      full_word ++ buffer_end := by
    rw [← ptd_buffer_build_from_pt A init full_word buffer_end full_pt
      .Top_ptz]
    simp only [ptz_buffer]
  rw [hbuf] at hparse
  have hsem : ptd_sem A init full_word
      (build_pt_dot_from_pt A init full_word full_pt .Top_ptz) =
      pt_sem full_pt := by
    rw [← sem_build_from_pt A init full_word full_pt .Top_ptz]
    simp only [ptz_sem]
  rw [hsem] at hparse
  have hcost := next_ptd_iter_cost A init full_word
    (build_pt_dot_from_pt A init full_word full_pt .Top_ptz) log_n_steps
  have hcost2 : pt_size full_pt = ptd_cost A init full_word
      (build_pt_dot_from_pt A init full_word full_pt .Top_ptz) + 1 := by
    have h := ptd_cost_build_from_pt A init full_word full_pt .Top_ptz
    simp only [ptz_cost] at h
    omega
  rcases hiter : next_ptd_iter A init full_word
      (build_pt_dot_from_pt A init full_word full_pt .Top_ptz) log_n_steps
    with _ | ptd'
  · rw [hiter] at hparse hcost
    have hparse' : (parse_fix A hsafe init [] (full_word ++ buffer_end)
        log_n_steps (fun _ => parse_subproof A init)).val =
        .Accept_sr (pt_sem full_pt) buffer_end := hparse
    have hcost' : ptd_cost A init full_word
        (build_pt_dot_from_pt A init full_word full_pt .Top_ptz) <
        2 ^ log_n_steps := hcost
    unfold parse
    rw [hparse']
    exact ⟨rfl, rfl, by omega⟩
  · rw [hiter] at hparse hcost
    obtain ⟨stk', heq, _⟩ := hparse
    have hcost' : ptd_cost A init full_word
        (build_pt_dot_from_pt A init full_word full_pt .Top_ptz) =
        2 ^ log_n_steps + ptd_cost A init full_word ptd' := hcost
    unfold parse
    rw [heq]
    show 2 ^ log_n_steps < pt_size full_pt
    omega

end Completeness_Proof

end Interpreter_complete

end LCC.MenhirLib
