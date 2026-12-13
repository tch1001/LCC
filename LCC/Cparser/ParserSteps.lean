/-
  LCC — Lean C Compiler
  Accounting for arbitrary executions of the actual LR stack machine.
-/
import LCC.Cparser.ParserBudget
import LCC.Cparser.ParseCompleteness

namespace LCC.Cparser.Parser.Budget

open LCC.MenhirLib LCC.MenhirLib.Interpreter

abbrev Stack := stack automaton
abbrev Top := state_of_stack automaton .Init'0
abbrev Input := Buffer grammar
abbrev Cell := Σ s : automaton.noninitstate, noninitstate_type automaton s

/-- Stack offsets increase by at least one on every reduction. Shifting
    one input token decreases them by 31. -/
def weight (xs : Stack) : Int := rhsNodeOffset (symb_stack_of_stack automaton xs)

theorem weight_cons (x : Cell) (xs : Stack) :
    weight (x :: xs) = nodeOffset (automaton.last_symb_of_non_init_state x.1) + weight xs :=
  List.sum_cons

/-- The offset cap holds throughout the stack, so it survives a pop. -/
def Fits : Stack → Prop
  | [] => True
  | x :: xs => weight (x :: xs) ≤ cap (.Ninit x.1) ∧ Fits xs

theorem Fits.bound {xs : Stack} (h : Fits xs) : weight xs ≤ cap (Top xs) := by
  cases xs with
  | nil => exact Int.le_refl 0
  | cons _ _ => exact h.1

private theorem pop_weight {syms : List grammar.symbol} {xs ys : Stack}
    {B : Type} {act : arrows_right B (syms.map grammar.symbol_semantic_type)} {v : B}
    (h : PopSpec automaton syms xs act ys v) (hf : Fits xs) :
    Fits ys ∧ weight xs = rhsNodeOffset syms + weight ys := by
  induction h with
  | Nil_pop_spec =>
    exact ⟨hf, (Int.zero_add _).symm⟩
  | Cons_pop_spec syms st xs _ sem ys res _ ih =>
    obtain ⟨hy, hw⟩ := ih hf.2
    refine ⟨hy, ?_⟩
    rw [weight_cons, hw]
    have he : rhsNodeOffset (automaton.last_symb_of_non_init_state st :: syms) =
        nodeOffset (automaton.last_symb_of_non_init_state st) + rhsNodeOffset syms := List.sum_cons
    change nodeOffset (automaton.last_symb_of_non_init_state st) + _ =
      rhsNodeOffset (automaton.last_symb_of_non_init_state st :: syms) + _
    rw [he, Int.add_assoc]

private theorem after_pop {xs ys zs : Stack} {p : grammar.production} {v}
    {b b' : Input} {check}
    (pop : PopSpec automaton (grammar.prod_rhs_rev p) xs (grammar.prod_action p) ys v)
    (h : reduce_step_cont automaton .Init'0 p b ys v check = .Progress_sr zs b')
    (hf : Fits xs) :
    Fits zs ∧ b' = b ∧ weight xs + 1 ≤ weight zs ∧
      ∃ s, goto_table s (prod_lhs p) ≠ none := by
  obtain ⟨hy, hw⟩ := pop_weight pop hf
  unfold reduce_step_cont at h
  split at h
  · rename_i d hg
    injection h with he hb
    subst zs b'
    have hgoto : goto_table (Top ys) (prod_lhs p) = some d := hg
    have hc := goto_bound hgoto
    have hs : nodeOffset (automaton.last_symb_of_non_init_state d.val) =
        nodeOffset (.NT (prod_lhs p)) := congrArg nodeOffset d.property.symm
    have hp : rhsNodeOffset (grammar.prod_rhs_rev p) + 1 ≤ nodeOffset (.NT (prod_lhs p)) :=
      production_node_bound p
    have hcap := hy.bound
    refine ⟨⟨?_, hy⟩, rfl, ?_, Top ys, by rw [hgoto]; exact Option.some_ne_none _⟩
    · rw [weight_cons]
      dsimp only
      rw [hs]
      omega
    · rw [weight_cons]
      dsimp only
      rw [hs]
      omega
  · contradiction

private theorem reduce_progress {xs ys : Stack} {p : grammar.production}
    {b b' : Input} {valid inv}
    (h : reduce_step automaton .Init'0 xs p b valid inv = .Progress_sr ys b')
    (hf : Fits xs) :
    Fits ys ∧ b' = b ∧ weight xs + 1 ≤ weight ys ∧
      ∃ s, goto_table s (prod_lhs p) ≠ none := by
  have hp := pop_spec_of_pop_eq automaton
    (Hp := fun _ => reduce_step_subproof0 automaton .Init'0 (valid trivial) (inv trivial))
    (action := grammar.prod_action p) rfl
  unfold reduce_step at h
  exact after_pop hp h hf

private theorem progress {xs ys : Stack} {b b' : Input} {safe inv}
    (h : step automaton safe .Init'0 xs b inv = .Progress_sr ys b')
    (hf : Fits xs) :
    Fits ys ∧ closing (Top xs) ≠ true ∧
      ((b' = b ∧ weight xs + 1 ≤ weight ys) ∨
       (b' = b.tail ∧ weight ys = weight xs - 31 ∧
         (b.head = token.EOF () → closing (Top ys) = true))) := by
  unfold step at h
  split at h
  · rename_i p hact
    obtain ⟨hy, hb, hw, s, hg⟩ := reduce_progress h hf
    exact ⟨hy, fun hc => hg (closing_goto hc hact s), .inl ⟨hb, hw⟩⟩
  · rename_i awt hact
    have hn : closing (Top xs) ≠ true := by
      change action_table (Top xs) = .Lookahead_act awt at hact
      rw [closing, hact]
      exact Bool.false_ne_true
    split at h
    · rename_i nextState he hawt
      injection h with heq hb
      subst ys b'
      have hw : nodeOffset (automaton.last_symb_of_non_init_state nextState) = -31 :=
        congrArg nodeOffset he.symm
      have hu := Int.le_trans hf.bound (cap_range _).2
      have hl := (cap_range (.Ninit nextState)).1
      refine ⟨⟨?_, hf⟩, hn, .inr ⟨rfl, ?_, ?_⟩⟩
      · rw [weight_cons]
        dsimp only
        rw [hw]
        omega
      · rw [weight_cons]
        dsimp only
        rw [hw]
        omega
      · intro hhead
        rw [hhead] at he
        exact eof_closing he
    · obtain ⟨hy, hb, hw, _⟩ := reduce_progress h hf
      exact ⟨hy, hn, .inl ⟨hb, hw⟩⟩
    · contradiction

/-- The final credit pays for one synthetic EOF. After shifting it the
    closing row cannot take a progress step, even on malformed input. -/
private inductive Remaining (xs : Stack) (b : Input) : Nat → Prop
  | word (tokens : List grammar.token) (hb : b = tokens ++ Parse.eofBuffer) :
      Remaining xs b (tokens.length + 1)
  | closed (hc : closing (Top xs) = true) : Remaining xs b 0

private theorem step_bound {xs ys : Stack} {b b' : Input} {safe inv} {n : Nat}
    (h : step automaton safe .Init'0 xs b inv = .Progress_sr ys b')
    (hf : Fits xs) (hr : Remaining xs b n) :
    ∃ m : Nat, Fits ys ∧ Remaining ys b' m ∧
      1 + 32 * (m : Int) - weight ys ≤ 32 * (n : Int) - weight xs := by
  obtain ⟨hy, hn, hprogress⟩ := progress h hf
  cases hr with
  | closed hc => exact False.elim (hn hc)
  | word tokens he =>
    rcases hprogress with ⟨rfl, hw⟩ | ⟨rfl, hw, hc⟩
    · exact ⟨_, hy, .word tokens he, by omega⟩
    · cases tokens with
      | nil =>
        subst b
        exact ⟨0, hy, .closed (hc rfl), by simp only [List.length_nil]; omega⟩
      | cons t ts =>
        rw [he, cons_app_buf, Buffer.tail_cons]
        exact ⟨_, hy, .word ts rfl, by simp only [List.length_cons]; omega⟩

/-- A run that keeps making progress consumes exactly the corresponding
    power of two in the step budget. -/
private theorem steps_bound {xs ys : Stack} {b b' : Input} {safe inv} {n logFuel : Nat}
    (h : (parse_fix automaton safe .Init'0 xs b logFuel inv).val = .Progress_sr ys b')
    (hf : Fits xs) (hr : Remaining xs b n) :
    ∃ m : Nat, Fits ys ∧ Remaining ys b' m ∧
      ((2 ^ logFuel : Nat) : Int) + 32 * (m : Int) - weight ys ≤
      32 * (n : Int) - weight xs := by
  induction logFuel generalizing xs ys b b' inv n with
  | zero => exact step_bound (safe := safe) h hf hr
  | succ r ih =>
    rw [parse_fix] at h
    rcases hfirst : parse_fix automaton safe .Init'0 xs b r inv with ⟨result, spec⟩
    rw [hfirst] at h
    cases result with
    | Fail_sr_full _ _ | Accept_sr _ _ => contradiction
    | Progress_sr mid buf =>
      have hmid : (parse_fix automaton safe .Init'0 xs b r inv).val = .Progress_sr mid buf :=
        congrArg Subtype.val hfirst
      obtain ⟨k, hfit, hk, hw⟩ := ih hmid hf hr
      obtain ⟨m, hfit', hm, hw'⟩ := ih
        (inv := fun _ => spec mid buf rfl) h hfit hk
      rw [Nat.pow_succ]
      exact ⟨m, hfit', hm, by omega⟩

/-- At most 32 steps per token, 32 for the final implicit EOF, and two
    more for the nullable-symbol offsets can result in progress. -/
theorem progress_bound {tokens : List grammar.token} {logFuel : Nat} {safe inv}
    {ys : Stack} {b' : Input}
    (h : (parse_fix automaton safe .Init'0 [] (tokens ++ Parse.eofBuffer) logFuel inv).val =
      .Progress_sr ys b') :
    2 ^ logFuel ≤ 32 * (tokens.length + 1) + 2 := by
  obtain ⟨m, hfit, _, hw⟩ := steps_bound h (show Fits [] from trivial) (.word tokens rfl)
  have hcap := Int.le_trans hfit.bound (cap_range _).2
  have hnil : weight [] = 0 := rfl
  omega

/-- On any list, even malformed or unterminated, the actual LR machine
    cannot exhaust the automatic budget. -/
theorem no_timeout (tokens : List grammar.token) :
    translation_unit_file (Parse.parser_log_fuel tokens) (tokens ++ Parse.eofBuffer) ≠
      .Timeout_pr := by
  have hlt : 32 * (tokens.length + 1) + 2 < 2 ^ Parse.parser_log_fuel tokens := by
    have h : tokens.length + 1 < 2 ^ ((tokens.length + 1).log2 + 1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at h
    rw [Parse.parser_log_fuel, Nat.pow_add]
    change _ < 1125899906842624 * 2 ^ (tokens.length + 1).log2
    omega
  unfold translation_unit_file Main.parse Interpreter.parse
  intro h
  split at h
  · contradiction
  · contradiction
  · rename_i _ _ hprogress
    exact Nat.not_le_of_gt hlt (progress_bound hprogress)

end LCC.Cparser.Parser.Budget

namespace LCC.Cparser.Parse

open Parser LCC.MenhirLib

/-- Once the concrete token stream exists, rejection by the source API
    comes from a genuine LR failure state and lookahead. -/
theorem parse_string_failure {filename text message : String} {tokens : List grammar.token}
    (ht : tokens_stream filename text = .ok tokens)
    (h : parse_string filename text = .error message) :
    ∃ s t, translation_unit_file (parser_log_fuel tokens) (tokens ++ eofBuffer) =
      .Fail_pr_full s t := by
  cases hp : translation_unit_file (parser_log_fuel tokens) (tokens ++ eofBuffer) with
  | Fail_pr_full s t => exact ⟨s, t, rfl⟩
  | Timeout_pr => exact False.elim (Budget.no_timeout tokens hp)
  | Parsed_pr ast rest =>
    have ha := (parse_tokens_success_iff filename tokens (parser_log_fuel tokens) ast).mpr
      ⟨rest, hp⟩
    have hc := (parse_tokens_with_source_success_iff filename text tokens
      (parser_log_fuel tokens) ast).mpr ha
    unfold parse_string at h
    rw [ht] at h
    cases hc.symm.trans h

end LCC.Cparser.Parse
