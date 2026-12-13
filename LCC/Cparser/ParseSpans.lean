/-
  LCC — Lean C Compiler
  Relate the located diagnostic pass to the real class and literal
  transformations. A merged literal spans the first through final piece.
-/
import LCC.Cparser.ParseReplay

namespace LCC.Cparser.Parse

open Parser
open Lexer (LocatedPreToken TokenSpan SourcePosition)

namespace Span

abbrev Piece := encoding × List char_code

/-- Original tokens of a nonempty literal run, their values in source
    order, and the two endpoints used for the merged span. -/
inductive Literals (l : loc) (start : SourcePosition) :
    List LocatedPreToken → List Piece → SourcePosition → Prop
  | first (value : Piece) (stop : SourcePosition) :
      Literals l start [⟨.tok (.STRING_LITERAL (value, l)), ⟨start, stop⟩⟩] [value] stop
  | snoc {raw ps stop} (value : Piece) (location : loc) (span : TokenSpan) :
      Literals l start raw ps stop →
      Literals l start (raw ++ [⟨.tok (.STRING_LITERAL (value, location)), span⟩])
        (ps ++ [value]) span.stop

def EndsRun (raw : List LocatedPreToken) : Prop :=
  ∀ x xs, raw = x :: xs → ∀ p, x.token ≠ .tok (.STRING_LITERAL p)

def Ordinary (t : token) : Prop := ∀ p, t ≠ .STRING_LITERAL p

/-- One span per parser token. Names retain their spelling and logical
    location. Each string accounts for a whole maximal run. -/
inductive Alignment : List LocatedPreToken → List token → List TokenSpan → Prop
  | nil : Alignment [] [] []
  | ordinary {t raw tokens spans} (s : TokenSpan) :
      Ordinary t → Alignment raw tokens spans →
      Alignment (⟨Preparser.eraseClass t, s⟩ :: raw) (t :: tokens) (s :: spans)
  | literals {l first last run values value raw tokens spans} :
      Literals l first run values last → EndsRun raw →
      Lexer.mergeRun l values = .ok value → Alignment raw tokens spans →
      Alignment (run ++ raw) (.STRING_LITERAL (value, l) :: tokens) (⟨first, last⟩ :: spans)

theorem Alignment.length {raw ts spans} (h : Alignment raw ts spans) :
    spans.length = ts.length := by
  induction h <;> simp_all

private theorem Literals.scan {l start raw ps stop} (h : Literals l start raw ps stop) :
    ∃ first : LocatedPreToken, first.span.start = start ∧
      ∀ rest, takeLocatedStringRun (raw ++ rest) =
        some (takeLocatedStringRun.go first l ps.reverse stop rest) := by
  induction h with
  | first p stop =>
    refine ⟨⟨.tok (.STRING_LITERAL (p, l)), ⟨start, stop⟩⟩, rfl, ?_⟩
    intro rest
    cases p
    rfl
  | snoc p location span _ ih =>
    obtain ⟨first, hstart, hscan⟩ := ih
    refine ⟨first, hstart, ?_⟩
    intro rest
    rw [List.append_assoc, hscan, List.reverse_append]
    cases p
    rw [List.singleton_append, takeLocatedStringRun.go]
    rfl

private theorem Literals.take {l start run ps stop rest} (h : Literals l start run ps stop)
    (he : EndsRun rest) :
    takeLocatedStringRun (run ++ rest) = some ⟨l, ps, ⟨start, stop⟩, rest⟩ := by
  obtain ⟨first, rfl, scan⟩ := h.scan
  rw [scan]
  cases rest with
  | nil => rw [takeLocatedStringRun.go, List.reverse_reverse]
  | cons x xs =>
    rw [takeLocatedStringRun.go, List.reverse_reverse]
    split
    · rename_i hx
      exact False.elim (he x xs rfl _ hx)
    · rfl

private theorem matches_erased (t : token) : preTokenMatches t (Preparser.eraseClass t) := by
  cases t <;> simp [Preparser.eraseClass, preTokenMatches]

private theorem Ordinary.ends {t : token} (h : Ordinary t) (s : TokenSpan)
    (rest : List LocatedPreToken) : EndsRun (⟨Preparser.eraseClass t, s⟩ :: rest) := by
  rintro x xs he p
  cases he
  cases t <;> simp [Preparser.eraseClass, Ordinary] at h ⊢

theorem Alignment.attach {raw ts spans} (h : Alignment raw ts spans) :
    ∃ out, attachLocatedParserTokens ts raw = some out ∧
      out.map LocatedToken.token = ts ∧ out.map LocatedToken.span = spans := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | ordinary s ho _ ih =>
    obtain ⟨out, hattach, ht, hs⟩ := ih
    refine ⟨⟨_, s⟩ :: out, ?_, by rw [List.map_cons, ht], by rw [List.map_cons, hs]⟩
    rw [attachLocatedParserTokens.eq_4 _ _ _ _ ho]
    simp [matches_erased, hattach]
  | @literals l first last run values value raw tokens spans hr he hm _ ih =>
    obtain ⟨out, hattach, ht, hs⟩ := ih
    refine ⟨⟨.STRING_LITERAL (value, l), ⟨first, last⟩⟩ :: out, ?_,
      by rw [List.map_cons, ht], by rw [List.map_cons, hs]⟩
    rcases value with ⟨enc, cs⟩
    rw [attachLocatedParserTokens, hr.take he]
    simp [hm, hattach, Except.toOption]

private abbrev Pending := Option (loc × List Piece)

private def InFlight : Pending → List LocatedPreToken → Prop
  | none, raw => raw = []
  | some (l, ps), raw => ∃ start stop, Literals l start raw ps.reverse stop

private theorem flush {p : Pending} {seen raw ts us}
    (hp : InFlight p seen) (he : EndsRun raw)
    (ha : ∃ spans, Alignment raw ts spans)
    (hf : Lexer.concatStringLiterals.flush p ts = .ok us) :
    ∃ spans, Alignment (seen ++ raw) us spans := by
  obtain ⟨spans, ha⟩ := ha
  rcases p with _ | ⟨l, ps⟩
  · change seen = [] at hp
    subst seen
    cases hf
    exact ⟨_, ha⟩
  · obtain ⟨start, stop, hl⟩ := hp
    rw [Lexer.concatStringLiterals.flush] at hf
    cases hm : Lexer.mergeRun l ps.reverse with
    | error _ => rw [hm] at hf; cases hf
    | ok value =>
      rcases value with ⟨enc, cs⟩
      rw [hm] at hf
      cases hf
      exact ⟨_, .literals hl he hm ha⟩

private theorem go {p : Pending} {seen raw ts us}
    (hp : InFlight p seen)
    (he : ts.map Preparser.eraseClass = raw.map LocatedPreToken.token)
    (hg : Lexer.concatStringLiterals.go p ts = .ok us) :
    ∃ spans, Alignment (seen ++ raw) us spans := by
  induction ts generalizing seen p raw us with
  | nil =>
    have hnil : raw = [] := by simpa using he.symm
    subst raw
    exact flush hp (by intro x xs h; cases h) ⟨_, .nil⟩ hg
  | cons t ts ih =>
    rcases raw with _ | ⟨⟨first, span⟩, raw⟩
    · cases he
    simp only [List.map_cons, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    by_cases h : Ordinary t
    · rw [Lexer.concatStringLiterals.go.eq_4 _ _ _ (fun e xs l => h ((e, xs), l))] at hg
      cases hnext : Lexer.concatStringLiterals.go none ts with
      | error _ => rw [hnext] at hg; cases hg
      | ok next =>
        obtain ⟨_, ha⟩ := ih (p := none) (seen := []) rfl he hnext
        rw [hnext] at hg
        exact flush hp (h.ends span raw) ⟨_, .ordinary span h ha⟩ hg
    unfold Ordinary at h
    obtain ⟨⟨⟨enc, cs⟩, l⟩, hne⟩ := Classical.not_forall.mp h
    obtain rfl := Classical.byContradiction hne
    change ∃ spans, Alignment
      (seen ++ (⟨.tok (.STRING_LITERAL ((enc, cs), l)), span⟩ :: raw)) us spans
    rw [← List.singleton_append, ← List.append_assoc]
    rcases p with _ | ⟨l₀, ps⟩
    · change seen = [] at hp
      subst seen
      rw [Lexer.concatStringLiterals.go] at hg
      exact ih (p := some (l, [(enc, cs)])) ⟨span.start, span.stop, .first _ _⟩ he hg
    · obtain ⟨start, stop, hl⟩ := hp
      rw [Lexer.concatStringLiterals.go] at hg
      refine ih (p := some (l₀, (enc, cs) :: ps)) ⟨start, span.stop, ?_⟩ he hg
      rw [List.reverse_cons]
      exact .snoc _ _ _ hl

/-- Alignment follows from preservation of pre-token payloads by
    classification and success of the actual string pass. -/
theorem alignment {raw : List LocatedPreToken} {ts us : List token}
    (he : ts.map Preparser.eraseClass = raw.map LocatedPreToken.token)
    (hm : Lexer.concatStringLiterals ts = .ok us) :
    ∃ spans, Alignment raw us spans :=
  go (p := none) (seen := []) rfl he hm

private theorem trailing (body : List token) : hasTrailingEof (body ++ [.EOF ()]) := by
  induction body with
  | nil => rfl
  | cons t body ih =>
    rw [List.cons_append, hasTrailingEof.eq_3 _ _ (by simp)]
    exact ih

theorem located {filename text : String} {raw warnings} {ts us : List token}
    (hl : Lexer.runLocated {} filename text = .ok (raw, warnings))
    (he : ts.map Preparser.eraseClass = raw.map LocatedPreToken.token)
    (hm : Lexer.concatStringLiterals ts = .ok us)
    (ht : Terminated us) :
    ∃ spans, Alignment raw us spans ∧ locatedParserSpans filename text us = some spans := by
  obtain ⟨spans, ha⟩ := alignment he hm
  obtain ⟨out, hattach, _, hspan⟩ := ha.attach
  refine ⟨_, ha, ?_⟩
  have htrail : withTrailingEof us = us := by
    obtain ⟨body, rfl, _⟩ := ht
    simp [withTrailingEof, trailing]
  simp [locatedParserSpans, hl, htrail, hattach, hspan, Except.toOption]

/-- Explicit contract at the lexer boundary. The located and lightweight
    scans agree, raw names are unclassified, and EOF is present. -/
structure Scanned (filename text : String) (raw : List LocatedPreToken) : Prop where
  located : ∃ warnings, Lexer.runLocated {} filename text = .ok (raw, warnings)
  tokens : Lexer.tokenize filename text = .ok (raw.map LocatedPreToken.token)
  names : ∀ t ∈ raw, Preparser.original t.token = t.token
  eof : (raw.map LocatedPreToken.token).getLast? = some (.tok (.EOF ()))

theorem tokens_stream_spans {filename text : String} {raw : List LocatedPreToken}
    {ts : List token} (hs : Scanned filename text raw)
    (h : tokens_stream filename text = .ok ts) (ht : Terminated ts) :
    ∃ spans, Alignment raw ts spans ∧ locatedParserSpans filename text ts = some spans := by
  obtain ⟨pre, classified, hlex, _, hc, hm⟩ := (tokens_stream_iff ..).mp h
  obtain ⟨warnings, hl⟩ := hs.located
  have heq := Except.ok.inj (hlex.symm.trans hs.tokens)
  subst pre
  apply located hl _ hm ht
  rw [hc.exact hs.eof, List.map_map]
  exact List.map_congr_left hs.names

/-- Supplies the scan contract using the projection theorem for the
    located lexer and lightweight facts about its token kinds. -/
theorem Scanned.of_projection {filename text : String} {pre : List PreToken}
    (ht : Lexer.tokenize filename text = .ok pre)
    (hp : ((Lexer.runLocated {} filename text).toOption.map
      (fun p => (p.1.map LocatedPreToken.token, p.2))) =
      (Lexer.run {} filename text).toOption)
    (hn : ∀ t ∈ pre, Preparser.original t = t)
    (he : ∃ body, pre = body ++ [.tok (.EOF ())] ∧ ∀ t ∈ body, t ≠ .tok (.EOF ())) :
    ∃ raw, Scanned filename text raw := by
  have ht' := ht
  unfold Lexer.tokenize at ht'
  cases hl : Lexer.run {} filename text with
  | error _ =>
    rw [hl] at ht'
    cases hr : Lexer.runLocated {} filename text <;> rw [hr] at ht' <;> cases ht'
  | ok pair =>
    obtain ⟨ts, warnings⟩ := pair
    rw [hl] at ht' hp
    cases ht'
    cases hr : Lexer.runLocated {} filename text with
    | error _ =>
      rw [hr] at hp
      cases hp
    | ok located =>
      obtain ⟨raw, ws⟩ := located
      rw [hr] at hp
      simp only [Except.toOption, Option.map, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨raw, ⟨ws, hr⟩, ht, ?_, ?_⟩
      · exact fun t h => hn _ (List.mem_map_of_mem h)
      · obtain ⟨body, he, _⟩ := he
        exact List.getLast?_eq_some_iff.mpr ⟨body, he⟩

/-- Diagnostic input ranges. Ordinary tokens have positive width and
    EOF is the zero-width marker at the end of the file. -/
def Within (limit : Nat) (eof : Prop) (s : TokenSpan) : Prop :=
  (eof ∧ s.start.byteOffset = limit ∧ s.stop.byteOffset = limit) ∨
  (¬ eof ∧ s.start.byteOffset < s.stop.byteOffset ∧ s.stop.byteOffset ≤ limit)

def Before (x y : LocatedPreToken) : Prop :=
  x.span.stop.byteOffset ≤ y.span.start.byteOffset

def Widths (limit : Nat) (raw : List LocatedPreToken) : Prop :=
  ∀ x ∈ raw, Within limit (x.token = .tok (.EOF ())) x.span

/-- The range hypotheses match the byte bounds on located lexer output. -/
theorem widths_of_bounds {limit : Nat} {raw : List LocatedPreToken}
    (hb : ∀ t ∈ raw, 0 ≤ t.span.start.byteOffset ∧ t.span.stop.byteOffset ≤ limit ∧
      (t.token ≠ .tok (.EOF ()) → t.span.start.byteOffset < t.span.stop.byteOffset))
    (he : ∃ body last, raw = body ++ [last] ∧ last.token = .tok (.EOF ()) ∧
      last.span.start.byteOffset = limit ∧ last.span.stop.byteOffset = limit ∧
      ∀ t ∈ body, t.token ≠ .tok (.EOF ())) : Widths limit raw := by
  obtain ⟨body, last, rfl, ht, hstart, hstop, hbody⟩ := he
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact .inr ⟨hbody _ h, (hb _ hx).2.2 (hbody _ h), (hb _ hx).2.1⟩
  · cases List.mem_singleton.mp h
    exact .inl ⟨ht, hstart, hstop⟩

private theorem Widths.literal {limit raw e l s} (h : Widths limit raw)
    (hm : ⟨.tok (.STRING_LITERAL (e, l)), s⟩ ∈ raw) :
    s.start.byteOffset < s.stop.byteOffset ∧ s.stop.byteOffset ≤ limit := by
  rcases h _ hm with ⟨ht, _⟩ | ⟨_, h⟩
  · cases ht
  · exact h

private theorem Literals.bound {limit l first last run ps}
    (hr : Literals l first run ps last) (hw : Widths limit run) (hp : run.Pairwise Before) :
    first.byteOffset < last.byteOffset ∧ last.byteOffset ≤ limit ∧
      ∃ x ∈ run, x.span.stop = last := by
  induction hr with
  | first value stop =>
    have h := hw.literal List.mem_cons_self
    exact ⟨h.1, h.2, _, List.mem_cons_self, rfl⟩
  | @snoc raw ps stop value location span _ ih =>
    obtain ⟨hp, _, hall⟩ := List.pairwise_append.mp hp
    obtain ⟨hlt, _, x, hx, hlast⟩ :=
      ih (fun t h => hw t (List.mem_append_left _ h)) hp
    have hmid := hall x hx _ List.mem_cons_self
    change x.span.stop.byteOffset ≤ span.start.byteOffset at hmid
    rw [hlast] at hmid
    have hs := hw.literal (List.mem_append_right _ List.mem_cons_self)
    exact ⟨Nat.lt_trans (Nat.lt_of_lt_of_le hlt hmid) hs.1, hs.2, _,
      List.mem_append_right _ List.mem_cons_self, rfl⟩

theorem Alignment.bound {limit raw ts spans} {i : Nat} {t : token} (ha : Alignment raw ts spans)
    (hw : Widths limit raw) (hp : raw.Pairwise Before) (ht : ts[i]? = some t) :
    ∃ s, spans[i]? = some s ∧ Within limit (t = .EOF ()) s := by
  induction ha generalizing i with
  | nil => simp at ht
  | @ordinary tok raw tokens spans s ho _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj ht
      have hs := hw _ List.mem_cons_self
      simp only [Preparser.eraseClass_eq_eof] at hs
      exact ⟨s, rfl, hs⟩
    | succ i =>
      exact ih (fun x h => hw x (List.mem_cons_of_mem _ h))
        (List.pairwise_cons.mp hp).2 (i := i) ht
  | literals hr _ _ _ ih =>
    obtain ⟨h₁, h₂, _⟩ := List.pairwise_append.mp hp
    cases i with
    | zero =>
      cases Option.some.inj ht
      obtain ⟨hpos, hlim, _⟩ := hr.bound (fun x h => hw x (List.mem_append_left _ h)) h₁
      exact ⟨_, rfl, .inr ⟨(by intro he; cases he), hpos, hlim⟩⟩
    | succ i =>
      exact ih (fun x h => hw x (List.mem_append_right _ h)) h₂ (i := i) ht

abbrev Context := ErrorReports.Buffer (ErrorReports.Position × ErrorReports.Position)

/-- The first failing token has only its own span. Later diagnostics
    also carry exactly the preceding token's span. -/
inductive DiagnosticAt (spans : List TokenSpan) : Nat → TokenSpan → Context → Prop
  | first {invalid} : spans[0]? = some invalid →
      DiagnosticAt spans 0 invalid (.One (errorSpan invalid))
  | next {i : Nat} {previous invalid} : spans[i]? = some previous →
      spans[i+1]? = some invalid →
      DiagnosticAt spans (i+1) invalid (.Two (errorSpan previous) (errorSpan invalid))

theorem diagnosticAt {spans : List TokenSpan} {i : Nat} {invalid : TokenSpan}
    (hi : spans[i]? = some invalid) :
    ∃ ctx, DiagnosticAt spans i invalid ctx ∧ spanBufferAt spans i = some ctx := by
  cases i with
  | zero => exact ⟨_, .first hi, by simp [spanBufferAt, hi]⟩
  | succ i =>
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hp := List.getElem?_eq_getElem (Nat.lt_trans (Nat.lt_succ_self i) hlt)
    exact ⟨_, .next hp hi, by simp [spanBufferAt, hi, hp]⟩

/-- The actual LR rejection uses a located report. Its primary span is
    for the failing token and is strictly positive within the file,
    unless the token is EOF, in which case the span is empty at the end.
    Only the upstream lexer contracts and stream termination are inputs. -/
theorem failure_report {filename text message : String} {raw : List LocatedPreToken}
    {ts : List grammar.token} (hs : Scanned filename text raw)
    (hw : Widths text.utf8ByteSize raw) (hp : raw.Pairwise Before)
    (ht : tokens_stream filename text = .ok ts) (he : Terminated ts)
    (hf : parse_string filename text = .error message) :
    ∃ state t i spans invalid ctx,
      translation_unit_file (parser_log_fuel ts) (ts ++ eofBuffer) = .Fail_pr_full state t ∧
      parserFailureIndex ts (parser_log_fuel ts) = some i ∧ ts[i]? = some t ∧
      Alignment raw ts spans ∧ locatedParserSpans filename text ts = some spans ∧
      spans[i]? = some invalid ∧ Within text.utf8ByteSize (t = token.EOF ()) invalid ∧
      DiagnosticAt spans i invalid ctx ∧
      message = ErrorReports.reportLocatedContext text
        { spans := ctx
          state := some (parser_state_number state)
          explanation := parserFailureExplanation state t true } := by
  obtain ⟨s, t, i, hfail, hi, htok⟩ := parse_string_failure_index ht he hf
  obtain ⟨spans, ha, hspans⟩ := tokens_stream_spans hs ht he
  obtain ⟨invalid, hinv, hbound⟩ := ha.bound hw hp htok
  obtain ⟨ctx, hctx, hbuf⟩ := diagnosticAt hinv
  exact ⟨s, t, i, spans, invalid, ctx, hfail, hi, htok, ha, hspans, hinv, hbound, hctx,
    Except.error.inj (hf.symm.trans (parse_string_report ht hfail hi hspans hbuf))⟩

end Span
end LCC.Cparser.Parse
