/-
  LCC — Lean C Compiler
  The position reported by the one-step diagnostic replay follows the
  same shifts as the verified, logarithmic-fuel interpreter.
-/
import LCC.Cparser.ParserSteps

namespace LCC.Cparser.Parse

open Parser LCC.MenhirLib LCC.MenhirLib.Interpreter Parser.Budget

private abbrev Safe := Validator_safe.safe_is_validator automaton parser_safe
private abbrev Inv (xs : Stack) := thunkP (StackInvariant automaton .Init'0 xs)
private abbrev Result := StepResult automaton .Init'0

private theorem replay_zero (b : Input) : replayBuffer b 0 = b := by
  apply Buffer.ext
  funext i
  simp [replayBuffer]

private theorem replay_succ (b : Input) (i : Nat) :
    replayBuffer b (i + 1) = (replayBuffer b i).tail := by
  apply Buffer.ext
  funext j
  simp only [replayBuffer, Buffer.buf_ofFn, Buffer.buf_tail, Nat.add_assoc, Nat.add_comm 1 j]

private def Cursor (b : Input) (shift : Bool) : Result → Prop
  | .Fail_sr_full _ t => t = b.head
  | .Progress_sr _ b' => b' = if shift then b.tail else b
  | .Accept_sr _ _ => True

private theorem reduce_cursor {xs : Stack} {p : grammar.production}
    {b : Input} {valid inv} :
    Cursor b false (reduce_step automaton .Init'0 xs p b valid inv) := by
  unfold reduce_step
  dsimp only
  unfold reduce_step_cont
  split <;> first | rfl | trivial

private theorem step_cursor {xs : Stack} {b : Input} {inv : Inv xs} :
    Cursor b (parserStepShifts xs b) (step automaton Safe .Init'0 xs b inv) := by
  unfold step
  split
  · rename_i p ha
    simp only [parserStepShifts, ha]
    exact reduce_cursor
  · rename_i action ha
    split
    · rename_i _ _ hs
      simp only [parserStepShifts, ha, hs]
      rfl
    · rename_i p hs
      simp only [parserStepShifts, ha, hs]
      exact reduce_cursor
    · rfl

/-- An unfinished chunk can be resumed at the corresponding replay
    cursor with any further number of steps. -/
private def Replay (start steps : Nat) (xs : Stack) (base : Input) (inv : Inv xs) :
    Result → Prop
  | .Fail_sr_full _ t =>
    ∃ i, t = base.buf i ∧ ∀ extra,
      traceParserFailure (steps + extra) start xs base inv = some i
  | .Accept_sr _ _ => ∀ extra, traceParserFailure (steps + extra) start xs base inv = none
  | .Progress_sr ys b =>
    ∃ i, b = replayBuffer base i ∧ ∀ extra (next : Inv ys),
      traceParserFailure (steps + extra) start xs base inv =
        traceParserFailure extra i ys base next

private theorem replay_one (start : Nat) (xs : Stack) (base : Input) (inv : Inv xs) :
    Replay start 1 xs base inv
      (parse_fix automaton Safe .Init'0 xs (replayBuffer base start) 0 inv).val := by
  rcases h : parse_fix automaton Safe .Init'0 xs (replayBuffer base start) 0 inv
    with ⟨sr, preserved⟩
  have hs : step automaton Safe .Init'0 xs (replayBuffer base start) inv = sr :=
    congrArg Subtype.val h
  have hc := step_cursor (b := replayBuffer base start) (inv := inv)
  rw [hs] at hc
  cases sr with
  | Fail_sr_full s t =>
    refine ⟨start, ?_, ?_⟩
    · change t = (replayBuffer base start).head at hc
      simpa only [Buffer.head, replayBuffer, Buffer.buf_ofFn, Nat.add_zero] using hc
    · intro extra
      rw [Nat.add_comm, traceParserFailure, h]
  | Accept_sr _ _ =>
    intro extra
    rw [Nat.add_comm, traceParserFailure, h]
  | Progress_sr ys b =>
    refine ⟨if parserStepShifts xs (replayBuffer base start) then start + 1 else start, ?_, ?_⟩
    · change b = if parserStepShifts xs (replayBuffer base start) then
        (replayBuffer base start).tail else replayBuffer base start at hc
      rw [hc]
      split <;> first | rfl | exact (replay_succ _ _).symm
    · intro extra next
      rw [Nat.add_comm, traceParserFailure, h]

private theorem prepend {start i first second : Nat} {xs ys : Stack}
    {base : Input} {inv : Inv xs} {next : Inv ys} {result : Result}
    (hp : ∀ n, traceParserFailure (first + n) start xs base inv =
      traceParserFailure n i ys base next)
    (hr : Replay i second ys base next result) :
    Replay start (first + second) xs base inv result := by
  cases result with
  | Fail_sr_full s t =>
    obtain ⟨j, hj, ht⟩ := hr
    exact ⟨j, hj, fun n => by rw [Nat.add_assoc, hp, ht]⟩
  | Accept_sr _ _ =>
    intro n
    rw [Nat.add_assoc, hp]
    exact hr n
  | Progress_sr zs b =>
    obtain ⟨j, hj, ht⟩ := hr
    exact ⟨j, hj, fun n inv' => by rw [Nat.add_assoc, hp, ht n inv']⟩

private theorem replay_all (logFuel start : Nat) (xs : Stack) (base : Input) (inv : Inv xs) :
    Replay start (2 ^ logFuel) xs base inv
      (parse_fix automaton Safe .Init'0 xs (replayBuffer base start) logFuel inv).val := by
  induction logFuel generalizing start xs inv with
  | zero => exact replay_one start xs base inv
  | succ r ih =>
    rw [parse_fix, Nat.pow_succ, Nat.mul_two]
    have h := ih start xs inv
    rcases hpf : parse_fix automaton Safe .Init'0 xs (replayBuffer base start) r inv
      with ⟨sr, spec⟩
    rw [hpf] at h
    cases sr with
    | Fail_sr_full _ _ =>
      obtain ⟨j, hj, ht⟩ := h
      exact ⟨j, hj, fun n => by rw [Nat.add_assoc, ht]⟩
    | Accept_sr _ _ =>
      intro n
      rw [Nat.add_assoc]
      exact h _
    | Progress_sr ys b =>
      obtain ⟨j, hj, ht⟩ := h
      subst b
      let next : Inv ys := fun _ => spec ys _ rfl
      exact prepend (fun n => ht n next) (ih j ys next)

private theorem word_at (tokens : List grammar.token) (i : Nat) :
    (tokens ++ eofBuffer : Input).buf i = tokens[i]?.getD (token.EOF ()) := by
  induction tokens generalizing i with
  | nil => simp [eofBuffer]
  | cons t ts ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [cons_app_buf, Buffer.buf_cons_succ, List.getElem?_cons_succ]
      exact ih i

/-- At every fuel choice the diagnostic replay reports a position
    exactly for a genuine failure, with the failing token at that index.
    Acceptances and exhausted explicit budgets yield no position. -/
theorem parserFailureIndex_spec (tokens : List grammar.token) (logFuel : Nat) :
    match translation_unit_file logFuel (tokens ++ eofBuffer) with
    | .Fail_pr_full _ t =>
      ∃ i, parserFailureIndex tokens logFuel = some i ∧
        t = tokens[i]?.getD (token.EOF ())
    | _ => parserFailureIndex tokens logFuel = none := by
  have h := replay_all logFuel 0 [] (tokens ++ eofBuffer)
    (fun _ => parse_subproof automaton .Init'0)
  rw [replay_zero] at h
  unfold translation_unit_file Main.parse Interpreter.parse
  rw [parserFailureIndex_eq]
  rcases hfix : parse_fix automaton Safe .Init'0 [] (tokens ++ eofBuffer) logFuel
      (fun _ => parse_subproof automaton .Init'0) with ⟨sr, preserved⟩
  rw [hfix] at h
  cases sr with
  | Fail_sr_full s t =>
    obtain ⟨i, hi, ht⟩ := h
    refine ⟨i, ht 0, ?_⟩
    rw [hi]
    exact word_at tokens i
  | Accept_sr _ _ => exact h 0
  | Progress_sr ys b =>
    obtain ⟨_, _, ht⟩ := h
    exact ht 0 (fun _ => preserved ys b rfl)

private def Accepted : Result → Prop
  | .Accept_sr _ _ => True
  | _ => False

private theorem step_closing {xs : Stack} {b : Input} {inv : Inv xs}
    (hc : closing (Top xs) = true) :
    Accepted (step automaton Safe .Init'0 xs b inv) := by
  unfold step
  split
  · rename_i p ha
    unfold reduce_step
    dsimp only
    unfold reduce_step_cont
    split
    · rename_i d hg
      change goto_table _ (prod_lhs p) = some d at hg
      rw [closing_goto hc ha] at hg
      contradiction
    · trivial
  · rename_i awt ha
    change action_table (Top xs) = .Lookahead_act awt at ha
    rw [closing, ha] at hc
    contradiction

private theorem closed_no_trace {xs : Stack} (n start : Nat) (base : Input) (inv : Inv xs)
    (hc : closing (Top xs) = true) : traceParserFailure n start xs base inv = none := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [traceParserFailure]
    rcases hp : parse_fix automaton Safe .Init'0 xs (replayBuffer base start) 0 inv
      with ⟨sr, spec⟩
    have hs : step automaton Safe .Init'0 xs (replayBuffer base start) inv = sr :=
      congrArg Subtype.val hp
    have h := step_closing (b := replayBuffer base start) (inv := inv) hc
    rw [hs] at h
    cases sr <;> first | rfl | exact False.elim h

private theorem shifted_eof {xs ys : Stack} {b b' : Input} {inv : Inv xs}
    (hp : step automaton Safe .Init'0 xs b inv = .Progress_sr ys b')
    (hs : parserStepShifts xs b = true) (he : b.head = token.EOF ()) :
    closing (Top ys) = true := by
  unfold step at hp
  split at hp
  · rename_i p ha
    simp [parserStepShifts, ha] at hs
  · rename_i awt ha
    split at hp
    · rename_i _ e _
      injection hp with heq _
      subst ys
      rw [he] at e
      exact eof_closing e
    · rename_i p hred
      simp [parserStepShifts, ha, hred] at hs
    · contradiction

private theorem trace_prefix {base : Input} {xs : Stack} {steps start j : Nat} {inv : Inv xs}
    (h : traceParserFailure steps start xs base inv = some j) :
    start ≤ j ∧ ∀ k, start ≤ k → k < j → base.buf k ≠ token.EOF () := by
  induction steps generalizing xs start inv with
  | zero => contradiction
  | succ n ih =>
    rw [traceParserFailure] at h
    rcases hp : parse_fix automaton Safe .Init'0 xs (replayBuffer base start) 0 inv
      with ⟨sr, spec⟩
    rw [hp] at h
    cases sr with
    | Fail_sr_full _ _ =>
      have : start = j := Option.some.inj h
      exact ⟨by omega, fun k h1 h2 => by omega⟩
    | Accept_sr _ _ => contradiction
    | Progress_sr ys b =>
      have hs : step automaton Safe .Init'0 xs (replayBuffer base start) inv =
          .Progress_sr ys b := congrArg Subtype.val hp
      dsimp only at h
      split at h
      · rename_i hshift
        obtain ⟨hle, hprefix⟩ := ih h
        refine ⟨by omega, ?_⟩
        intro k hk hkj
        by_cases heq : k = start
        · subst k
          intro he
          have hhead : (replayBuffer base start).head = token.EOF () := by
            simpa only [replayBuffer, Buffer.head, Buffer.buf_ofFn, Nat.add_zero] using he
          rw [closed_no_trace _ _ _ _ (shifted_eof hs hshift hhead)] at h
          contradiction
        · exact hprefix k (by omega) hkj
      · exact ih h

/-- Replay never skips an EOF, even for raw streams containing tokens
    after an early EOF. It can point just past the list for implicit EOF. -/
theorem parserFailureIndex_bounds {tokens : List grammar.token} {logFuel i : Nat}
    (h : parserFailureIndex tokens logFuel = some i) :
    i ≤ tokens.length ∧ ∀ k < i, tokens[k]? ≠ some (token.EOF ()) := by
  rw [parserFailureIndex_eq] at h
  obtain ⟨_, hp⟩ := trace_prefix h
  have hn : ∀ k < i, tokens[k]?.getD (token.EOF ()) ≠ token.EOF () := by
    intro k hk
    rw [← word_at]
    exact hp k (Nat.zero_le _) hk
  constructor
  · apply Nat.le_of_not_gt
    intro hlt
    exact hn _ hlt (by simp)
  · intro k hk he
    exact hn k hk (by rw [he]; rfl)

private theorem before_end {tokens : List token} {i : Nat} (he : Terminated tokens)
    (hp : ∀ k < i, tokens[k]? ≠ some (token.EOF ())) : i < tokens.length := by
  obtain ⟨body, rfl, _⟩ := he
  have hle : i ≤ body.length := by
    apply Nat.le_of_not_gt
    intro hj
    exact hp body.length hj (by simp)
  simpa using Nat.lt_succ_of_le hle

/-- On correctly terminated input the reported token actually occurs at
    the returned zero-based index, including failure at the explicit EOF. -/
theorem parserFailureIndex_token {tokens : List grammar.token} {logFuel : Nat}
    {s : state} {t : token} (he : Terminated tokens)
    (h : translation_unit_file logFuel (tokens ++ eofBuffer) = .Fail_pr_full s t) :
    ∃ i, parserFailureIndex tokens logFuel = some i ∧ tokens[i]? = some t := by
  have hs := parserFailureIndex_spec tokens logFuel
  rw [h] at hs
  obtain ⟨i, hi, ht⟩ := hs
  obtain ⟨_, hp⟩ := parserFailureIndex_bounds hi
  have hlt : i < tokens.length := before_end he hp
  refine ⟨i, hi, ?_⟩
  rw [ht, List.getElem?_eq_getElem hlt]
  rfl

/-- The real source wrapper's failure and its diagnostic replay point
    to the same token of a terminated stream. -/
theorem parse_string_failure_index {filename text message : String}
    {tokens : List grammar.token} (ht : tokens_stream filename text = .ok tokens)
    (he : Terminated tokens) (h : parse_string filename text = .error message) :
    ∃ s t i, translation_unit_file (parser_log_fuel tokens) (tokens ++ eofBuffer) =
      .Fail_pr_full s t ∧ parserFailureIndex tokens (parser_log_fuel tokens) = some i ∧
      tokens[i]? = some t := by
  obtain ⟨s, t, hp⟩ := parse_string_failure ht h
  obtain ⟨i, hi, hw⟩ := parserFailureIndex_token he hp
  exact ⟨s, t, i, hp, hi, hw⟩

end LCC.Cparser.Parse
