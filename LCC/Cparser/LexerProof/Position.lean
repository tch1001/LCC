/- Physical UTF-8 spans on the successful located path. -/
import LCC.Cparser.LexerProof.Located

namespace LCC.Cparser.Lexer

/-- Physical cursor over a source fragment, counting UTF-8 bytes. -/
inductive Advance : Nat → Nat → Text → Nat → Nat → Prop
  | nil {n bol} : Advance n bol [] n bol
  | newline {n bol tail n' bol'} : Advance (n + 1) (n + 1) tail n' bol' →
      Advance n bol ('\n' :: tail) n' bol'
  | char {n bol c tail n' bol'} : c ≠ '\n' → Advance (n + c.utf8Size) bol tail n' bol' →
      Advance n bol (c :: tail) n' bol'

theorem Advance.offset {n bol chars n' bol'} (h : Advance n bol chars n' bol') :
    n' = n + (String.ofList chars).utf8ByteSize := by
  induction h with
  | nil => simp
  | newline _ ih =>
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
      show '\n'.utf8Size = 1 by rfl, ← Nat.add_assoc]; exact ih
  | char _ _ ih =>
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
      ← Nat.add_assoc]; exact ih

/-- A token's half-open span contains exactly a spelling at its logical
    start. The pragma scanner starts recording just after the leading '#'.
    EOF is at the end of the physical input. -/
inductive Covered (cfg : Config) (l : loc) (t : PreToken) (rest : Text)
    (b' : Bool) (l' : loc) : Text → Prop
  | eof : t = eofToken → rest = [] → l' = l → Covered cfg l t rest b' l' []
  | regular {b chars} : Lexeme cfg b l chars rest (some t) b' l' →
      Covered cfg l t rest b' l' chars
  | pragma {line} : '\n' ∉ line → Directive l line (some t) l' →
      Covered cfg l t rest b' l' (line ++ ['\n'])

theorem Covered.empty_iff {cfg l t rest b' l' chars} (h : Covered cfg l t rest b' l' chars) :
    chars = [] ↔ t = eofToken := by
  cases h with
  | eof he _ _ => simp [he]
  | regular hl => simp [hl.nonempty, hl.ordinary.ne_eof]
  | pragma _ hd => cases hd; simp [eofToken]

namespace Proof

theorem width_eq (c : Char) : utf8ByteLength c = c.utf8Size := by
  simp only [utf8ByteLength, Char.utf8Size, Char.toNat, UInt32.le_iff_toNat_le]
  rfl

theorem utf8_width (chars : Text) :
    utf8ByteLengthList chars = (String.ofList chars).utf8ByteSize := by
  suffices ∀ off, chars.foldl (fun n c => n + utf8ByteLength c) off =
      off + (String.ofList chars).utf8ByteSize by simpa [utf8ByteLengthList] using this 0
  intro off
  induction chars generalizing off with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih, width_eq, String.ofList_cons, String.utf8ByteSize_append,
      String.utf8ByteSize_singleton, Nat.add_assoc]

theorem bytes_length (bs : ByteArray) : bs.toList.length = bs.size := by
  suffices ∀ i acc, (ByteArray.toList.loop bs i acc).length = bs.size - i + acc.length by
    simpa [ByteArray.toList] using this 0 []
  intro i acc
  induction i, acc using ByteArray.toList.loop.induct bs with
  | case1 i acc h ih =>
    rw [ByteArray.toList.loop, if_pos h, ih, List.length_cons]; omega
  | case2 i acc h =>
    rw [ByteArray.toList.loop, if_neg h, List.length_reverse]; omega

theorem advance_sound (off bol : Nat) (chars rest : Text) :
    Advance off bol chars (advanceBytes off bol chars.length (chars ++ rest)).1
      (advanceBytes off bol chars.length (chars ++ rest)).2 := by
  induction chars generalizing off bol with
  | nil => exact .nil
  | cons c cs ih =>
    rw [List.length_cons, List.cons_append, advanceBytes, width_eq]
    by_cases hc : c = '\n'
    · subst c; exact .newline (ih _ _)
    · rw [if_neg (by simpa using hc)]
      exact .char hc (ih _ _)

/-- Input partition immediately around one located token. -/
def Partition (cfg : Config) (input : Text) (skipped : Nat) (r : LocatedScan) (l' : loc) : Prop :=
  ∃ before chars, input = before ++ r.startChars ∧ r.startChars = chars ++ r.rest ∧
    r.skipped = skipped + before.length ∧ r.consumed = chars.length ∧
    Covered cfg r.startLoc r.token r.rest r.lineBegin l' chars

theorem Partition.prepend {cfg input skipped n r l'} {ws : Text}
    (h : Partition cfg input n r l') (hn : n = skipped + ws.length) :
    Partition cfg (ws ++ input) skipped r l' := by
  obtain ⟨before, chars, rfl, hs, hb, hw, hc⟩ := h
  exact ⟨ws ++ before, chars, by simp, hs, by rw [hb, hn, List.length_append, Nat.add_assoc], hw, hc⟩

theorem next_partition {cfg bound fuel b input skipped s s' r}
    (h : nextTokenLocatedWithLength cfg bound fuel b input skipped s = .ok (r, s')) :
    Partition cfg input skipped r (currentLoc s') := by
  induction fuel generalizing b input skipped s with
  | zero => rw [nextTokenLocatedWithLength] at h; cases h
  | succ fuel ih =>
    rw [nextTokenLocatedWithLength] at h
    split at h
    · obtain ⟨⟨trimmed, w⟩, sm, ht, hh⟩ := bind_ok h
      obtain ⟨hr, _, ws, rfl, hw⟩ := trim_sound (cfg := cfg) ht
      apply Partition.prepend (n := skipped + w) _ (by simp [hw])
      dsimp only at hh
      split at hh
      · rw [bind_get] at hh
        obtain ⟨⟨tok, rest, n⟩, sh, hd, hp⟩ := bind_ok hh
        obtain ⟨line, rfl, hn, he, hdir⟩ := hash_sound hd
        cases tok with
        | some t =>
          cases hp
          exact ⟨['#'], line ++ ['\n'], rfl, by simp, rfl, by simp [hn], .pragma he hdir⟩
        | none =>
          rw [show '#' :: (line ++ '\n' :: rest) = ('#' :: line ++ ['\n']) ++ rest by simp]
          exact (ih hp).prepend (by simp; omega)
      · rw [bind_get] at hh
        obtain ⟨⟨step, n⟩, si, hi, hp⟩ := bind_ok hh
        have ha := initial_sound hr hi
        generalize hloc : currentLoc si = ended at ha
        cases ha with
        | eof => cases hp; exact ⟨[], [], rfl, rfl, rfl, rfl, .eof rfl rfl hloc⟩
        | skip he hn hl => rw [he]; exact (ih hp).prepend (by rw [hn])
        | emit he hn hl => cases hp; exact ⟨[], _, rfl, he, rfl, hn, .regular (hloc.symm ▸ hl)⟩
    · rw [bind_get] at h
      obtain ⟨⟨step, n⟩, si, hi, hp⟩ := bind_ok h
      have ha := initial_sound (b := false) (by simp [Ready]) hi
      generalize hloc : currentLoc si = ended at ha
      cases ha with
      | eof => cases hp; exact ⟨[], [], rfl, rfl, rfl, rfl, .eof rfl rfl hloc⟩
      | skip he hn hl => rw [he]; exact (ih hp).prepend (by rw [hn])
      | emit he hn hl => cases hp; exact ⟨[], _, rfl, he, rfl, hn, .regular (hloc.symm ▸ hl)⟩


end Proof

def logical (p : SourcePosition) : loc := ⟨p.filename, p.line⟩

/-- Partition into trivia, one token spelling and the remainder. -/
def InPosition (cfg : Config) (off bol : Nat) (input : Text) (lt : LocatedPreToken)
    (rest : Text) : Prop :=
  ∃ before chars b', input = before ++ (chars ++ rest) ∧
    Advance off bol before lt.span.start.byteOffset lt.span.start.beginningOfLine ∧
    Advance lt.span.start.byteOffset lt.span.start.beginningOfLine chars
      lt.span.stop.byteOffset lt.span.stop.beginningOfLine ∧
    Covered cfg (logical lt.span.start) lt.token rest b' (logical lt.span.stop) chars

inductive Positions (cfg : Config) : Nat → Nat → Text → List LocatedPreToken → Prop
  | last {off bol input lt} : lt.token = eofToken → InPosition cfg off bol input lt [] →
      Positions cfg off bol input [lt]
  | cons {off bol input lt rest ts} : lt.token ≠ eofToken → InPosition cfg off bol input lt rest →
      Positions cfg lt.span.stop.byteOffset lt.span.stop.beginningOfLine rest ts →
      Positions cfg off bol input (lt :: ts)

namespace Proof

def placed (off bol : Nat) (input : Text) (r : LocatedScan) (l' : loc) : LocatedPreToken :=
  let start := advanceBytes off bol r.skipped input
  let stop := advanceBytes start.1 start.2 r.consumed r.startChars
  ⟨r.token, ⟨⟨r.startLoc.filename, r.startLoc.lineno, start.2, start.1⟩,
      ⟨l'.filename, l'.lineno, stop.2, stop.1⟩⟩⟩

theorem placed_sound {cfg input r l'} (h : Partition cfg input 0 r l') (off bol) :
    InPosition cfg off bol input (placed off bol input r l') r.rest := by
  obtain ⟨before, chars, rfl, hs, hb, hw, hc⟩ := h
  refine ⟨before, chars, r.lineBegin, by rw [hs], ?_, ?_, hc⟩
  · dsimp only [placed]
    rw [hb, Nat.zero_add]
    exact advance_sound _ _ _ _
  · dsimp only [placed]
    rw [hs, hw]
    exact advance_sound _ _ _ _

theorem positions_loop {cfg bound fuel b input acc off bol s s' out}
    (h : tokenizeLocatedLoopFrom cfg bound fuel b input acc off bol s = .ok (out, s')) :
    ∃ ts, out = acc.reverse ++ ts ∧ Positions cfg off bol input ts := by
  induction fuel generalizing b input acc off bol s with
  | zero => rw [tokenizeLocatedLoopFrom] at h; cases h
  | succ fuel ih =>
    rw [tokenizeLocatedLoopFrom] at h
    obtain ⟨r, sm, hs, hh⟩ := bind_ok h
    have hp := placed_sound (next_partition hs) off bol
    have hn := next_project cfg bound bound b input 0 s
    rw [hs] at hn
    have heof : r.token = eofToken → r.rest = [] := by
      intro he
      cases ht : nextTokenWithBound cfg bound bound b input s with
      | error _ => rw [ht] at hn; cases hn
      | ok y =>
        rw [ht] at hn
        change some (eraseScan r, sm) = some y at hn
        cases hn
        rcases (next_sound ht).end_or_consumes with ⟨_, _, hrest⟩ | ⟨ho, _⟩
        · exact hrest
        · exact False.elim (ho.ne_eof he)
    rw [bind_get] at hh
    rcases r with ⟨t, rest, lb, startChars, startLoc, skipped, consumed⟩
    dsimp only at hh heof hp
    split at hh
    · cases hh
      obtain rfl := heof rfl
      exact ⟨[_], List.reverse_cons, .last rfl hp⟩
    · rename_i hne
      obtain ⟨ts, he, hpos⟩ := ih hh
      exact ⟨_ :: ts, by rw [he, List.reverse_cons, List.append_assoc]; rfl, .cons hne hp hpos⟩

end Proof

theorem runLocated_positions {cfg filename text ts warnings}
    (h : runLocated cfg filename text = .ok (ts, warnings)) :
    Positions cfg 0 0 text.toList ts := by
  unfold runLocated tokenizeLocatedLoop at h
  dsimp only [StateT.run] at h
  have hz : text.toUTF8.toList.length - utf8ByteLengthList text.toList = 0 := by
    rw [Proof.bytes_length, Proof.utf8_width, String.ofList_toList]
    exact Nat.sub_self _
  rw [hz] at h
  split at h
  · rename_i hl; cases h
    obtain ⟨tokens, he, hs⟩ := Proof.positions_loop hl
    exact he.symm ▸ hs
  · cases h

/-- An ordered stream of byte ranges with a single empty marker at the
    physical end. Every ordinary token has positive width. -/
def SpanBounds (first limit : Nat) (ts : List LocatedPreToken) : Prop :=
  (∀ t ∈ ts, first ≤ t.span.start.byteOffset ∧ t.span.stop.byteOffset ≤ limit ∧
    (t.token ≠ eofToken → t.span.start.byteOffset < t.span.stop.byteOffset)) ∧
  ts.Pairwise (fun t u => t.span.stop.byteOffset ≤ u.span.start.byteOffset) ∧
  ∃ body last, ts = body ++ [last] ∧ last.token = eofToken ∧
    last.span.start.byteOffset = limit ∧ last.span.stop.byteOffset = limit ∧
    ∀ t ∈ body, t.token ≠ eofToken

theorem Positions.bounds {cfg off bol input ts} (h : Positions cfg off bol input ts) :
    SpanBounds off (off + (String.ofList input).utf8ByteSize) ts := by
  induction h with
  | @last off bol input lt ht hp =>
    obtain ⟨before, chars, _, rfl, ha, hb, hc⟩ := hp
    obtain rfl := hc.empty_iff.mpr ht
    have ho := ha.offset
    have hs := hb.offset
    simp [SpanBounds, ho, hs, ht]
    exact ⟨[], lt, rfl, ht, ho, by simp [hs, ho], by simp⟩
  | @cons off bol input lt rest ts ht hp _ ih =>
    obtain ⟨before, chars, _, rfl, ha, hb, hc⟩ := hp
    have ho := ha.offset
    have hs := hb.offset
    have hpos : 0 < (String.ofList chars).utf8ByteSize := by
      have hne := mt hc.empty_iff.mp ht
      cases chars with
      | nil => contradiction
      | cons c cs =>
        rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
          ← Proof.width_eq]
        unfold utf8ByteLength; repeat' first | omega | split
    have hstart : off ≤ lt.span.start.byteOffset := by omega
    have hstep : lt.span.start.byteOffset < lt.span.stop.byteOffset := by omega
    rw [String.ofList_append, String.ofList_append, String.utf8ByteSize_append,
      String.utf8ByteSize_append, ← Nat.add_assoc, ← Nat.add_assoc, ← ho, ← hs]
    obtain ⟨hall, hchain, body, last, he, heof, hlast, hstop, hbody⟩ := ih
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun t hm => (hall t hm).1, hchain⟩,
      lt :: body, last, by rw [he]; rfl, heof, hlast, hstop, ?_⟩
    · intro t hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨hstart, Nat.le_add_right _ _, fun _ => hstep⟩
      · obtain ⟨hts, hte, hw⟩ := hall t hm
        exact ⟨by omega, hte, hw⟩
    · intro t hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ht
      · exact hbody _ hm

theorem runLocated_bounds {cfg filename text ts warnings}
    (h : runLocated cfg filename text = .ok (ts, warnings)) :
    SpanBounds 0 text.utf8ByteSize ts := by
  simpa using (runLocated_positions h).bounds

end LCC.Cparser.Lexer
