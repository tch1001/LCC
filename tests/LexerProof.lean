import LCC.Cparser.LexerProof

open LCC.Cparser.Lexer

#print axioms mergeRun_sound
#print axioms Joined.contents
#print axioms concatStringLiterals_sound
#print axioms concatStringLiterals_eof
#print axioms Proof.span_sound
#print axioms Proof.takeUpTo_sound
#print axioms Proof.literal_sound
#print axioms Proof.opening_sound
#print axioms Proof.ppNumber_sound
#print axioms Proof.number_sound
#print axioms Proof.multiline_sound
#print axioms Proof.singleline_sound
#print axioms Proof.hash_sound
#print axioms Proof.keyword_ordinary
#print axioms Proof.punctuation_sound
#print axioms Proof.initial_sound
#print axioms Proof.next_sound
#print axioms Proof.loop_sound
#print axioms run_sound
#print axioms tokenize_sound
#print axioms tokenize_eof
#print axioms Stream.wellFormed

open LCC.Cparser

-- From exact spellings to a kernel-checked derivation, including Unicode,
-- a mapping directive, punctuation overlapping shorter prefixes and EOF.
private def mapped : loc := ⟨"mapped.c", 73⟩
private def source := "  # 73 \"mapped.c\"\n__extension__ int $x>>=0x1p+2; /* c */ u\"😀\"//end"
private def tokens : List PreToken :=
  [.tok (.INT mapped), .name "$x" mapped, .tok (.RIGHT_ASSIGN mapped),
   .tok (.CONSTANT (.CONST_FLOAT ⟨true, some "1", none, some "+2", none⟩, mapped)),
   .tok (.SEMICOLON mapped), .tok (.STRING_LITERAL ((.EncU16, [0xd83d, 0xde00]), mapped)),
   .tok (.EOF ())]

set_option maxHeartbeats 2000000 in
example : Lexed "f.i" source tokens := tokenize_sound (by decide +kernel)

example : Lexed "t" " \n/*\n*/ //end" [.tok (.EOF ())] := tokenize_sound (by decide +kernel)

-- Same suffix after an octal digit invalidates the complete pp-number.
#guard (tokenize "t" "08u").isOk = false
#guard (tokenize "t" "0x1p+").isOk = false
#guard (tokenize "t" "x #pragma once\n").isOk = false

example : Merged [.STRING_LITERAL ((.EncNone, [97]), mapped),
    .STRING_LITERAL ((.EncWide, [98]), mapped), .EOF ()]
    [.STRING_LITERAL ((.EncWide, [97, 98]), mapped), .EOF ()] :=
  concatStringLiterals_sound (by decide +kernel)

#print axioms Proof.literal_stable
#print axioms Proof.scan_shrinks
#print axioms Proof.next_stable
#print axioms Proof.loop_stable
#print axioms run_bound
#print axioms runLocated_project
#print axioms Proof.utf8_width
#print axioms Proof.next_partition
#print axioms runLocated_positions
#print axioms runLocated_bounds

-- A pragma starts after '#', its stop includes the newline. Byte offsets
-- include both bytes of the acute accent code point.
#guard match runLocated {} "t" "  #pragma é\n\"é\" " with
  | .ok (ts, _) => ts.map (fun t => (t.span.start.byteOffset, t.span.stop.byteOffset)) ==
        [(3, 13), (13, 17), (18, 18)]
  | _ => false
#print axioms decodeUtf8Bytes_sound
#print axioms decodeUtf8Bytes_complete
#print axioms decodeUtf8Bytes_iff
#print axioms tokenizeBytes_iff
#print axioms tokenizeBytes_sound

example (s : String) : tokenizeBytes "f" s.toUTF8 = tokenize "f" s :=
  tokenizeBytes_utf8 _ _

-- Boundary cases for overlong and surrogate encodings.
#guard (decodeUtf8Bytes [0xe0, 0x9f, 0xbf]).isOk = false
#guard (decodeUtf8Bytes [0xed, 0xa0, 0x80]).isOk = false
#guard (decodeUtf8Bytes [0xf4, 0x8f, 0xbf, 0xbf]).isOk
#guard (decodeUtf8Bytes [0xf4, 0x90, 0x80, 0x80]).isOk = false
#print axioms Proof.span_complete
#print axioms Proof.opening_complete
#print axioms Proof.marker_complete
#print axioms Proof.pragma_complete
#print axioms tokenize_at
#print axioms tokenize_name
#print axioms tokenize_integer

-- Select the *second* same-location token occurrence by its token prefix.
example : ∃ before rest, "x x".toList = before ++ ("x".toList ++ rest) ∧
    1 ≤ before.length ∧ Identifier "x".toList rest := by
  have h : tokenize "f.i" "x x" = .ok
      ([.name "x" ⟨"f.i", 1⟩] ++ [.name "x" ⟨"f.i", 1⟩, eofToken]) := by decide +kernel
  obtain ⟨before, rest, he, hlen, hi, _⟩ :=
    tokenize_name (left := [.name "x" ⟨"f.i", 1⟩]) h
  exact ⟨before, rest, he, hlen, hi⟩

#print axioms mergeRun_iff
#print axioms concatStringLiterals_iff
#print axioms concatStringLiterals_idempotent
#print axioms Proof.units_utf8
#print axioms Proof.units_utf16
#print axioms Spelling.units_encoded
#print axioms tokenize_payload

-- Largest allowed numeric escape is preserved exactly, never re-encoded.
#guard (tokenize "t" "\"\\xFFFFFFFFFFFFFFFF\"") =
  .ok [.tok (.STRING_LITERAL ((.EncNone, [2^64-1]), ⟨"t", 1⟩)), eofToken]
#guard (tokenize "t" "\"\\x10000000000000000\"").isOk = false
