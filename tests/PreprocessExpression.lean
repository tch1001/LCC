import LCC.Cparser.Preprocess.Complete

open LCC.Cparser.Preprocess

#print axioms Expression.eval_sound
#print axioms Expression.eval_range
#print axioms resolveDefined_sound
#print axioms Resolves.complete
#print axioms Expression.Evaluates.complete
#print axioms Expression.Evaluates.unique
#print axioms translates_iff

private def branch (expr : String) : Option String :=
  run {} ("#define X 4\n#if " ++ expr ++ "\nY\n#else\nN\n#endif\n")

#guard branch "defined(X) && X >= 4 && !defined(NO)" == some "Y\n"
#guard branch "((7 * 9 + 1) == 64) && ((0x35U & 0x0fU) == 5U)" == some "Y\n"
#guard branch "defined X && !X" == some "N\n"
#guard branch "!X + 1" == some "Y\n"
#guard branch "1 + 2 * 3 == 7" == some "Y\n"
#guard branch "(1 + 2) * 3 == 9" == some "Y\n"
#guard branch "10 - 5 - 2 == 3" == some "Y\n"
#guard branch "0 || 0 && 1" == some "N\n"
#guard branch "1 || 0 && 0" == some "Y\n"
#guard branch "17 / 5 == 3 && 17 % 5 == 2" == some "Y\n"
#guard branch "(010 | 3) == 11 && (010 ^ 9) == 1" == some "Y\n"
#guard branch "0x7fffffffffffffff" == some "Y\n"
#guard branch "0xffffffffffffffffU == -1" == some "Y\n"
#guard branch "0x1ffffffffffffffffU" == none
#guard branch "9223372036854775808" == none
#guard branch "0x8000000000000000 > 0 && 0x8000000000000000 == 1 << 62 << 1" == none
#guard branch "0x8000000000000000 > 0 && 0x8000000000000000 == 1u << 63" == some "Y\n"
#guard branch "9223372036854775807 + 1" == none
#guard branch "9223372036854775807 * 2" == none
#guard branch "1 - 2 == -1 && 1 - 2 < 0" == some "Y\n"
#guard branch "1 - 2u > 0 && -1 > 0u && -1 < 0" == some "Y\n"
#guard branch "- 1 - - 2 == + 1 && 2 * -3 == -6 && -7 / 2 == -3 && -7 % 2 == -1" == some "Y\n"
#guard branch "~0 == -1 && ~0u == 0xffffffffffffffff && (-1 & 0xf0) == 0xf0 && (-1 ^ 1) == -2" == some "Y\n"
#guard branch "!-1 || -!0 != -1" == some "N\n"
#guard branch "(1 ? -1 : 0u) > 0" == some "Y\n"
#guard branch "-8 >> 1 == -4" == some "Y\n"
#guard branch "-1 << 1" == none
#guard branch "-9223372036854775807 - 1 < 0" == some "Y\n"
#guard branch "-9223372036854775807 - 2" == none
#guard branch "(-9223372036854775807 - 1) / -1" == none
#guard branch "(-9223372036854775807 - 1) % -1" == none
#guard branch "- (-9223372036854775807 - 1)" == none
#guard branch "1 -" == none
#guard branch "* 1" == none
#guard branch "1 ! 2" == none
#guard branch "1 (2)" == none
#guard branch "1 << 1" == some "Y\n"
#guard branch "(4 << 16) + 9 >= ((4) << 16) + (10)" == some "N\n"
#guard branch "1 << 2 + 1 == 8 && 255 >> 4 == 15" == some "Y\n"
#guard branch "1 << 62" == some "Y\n"
#guard branch "1 << 63" == none
#guard branch "1 >> 64" == none
#guard branch "0 && 1 / 0" == none
#guard branch "1 / 0" == none
#guard branch "0x" == none
#guard branch "09" == none
#guard branch "(1)(2)" == none
#guard branch "defined(1)" == none
#guard branch "defined(" == none
#guard branch "1 ? 2 : 3" == some "Y\n"
#guard branch "0 ? 1 : 0 ? 1 : 2" == some "Y\n"
#guard branch "1 ? 1 ? 0 : 1 : 1" == some "N\n"
#guard branch "(1 || 0 ? 0 : 1) + (0 ? 1 : 0)" == some "N\n"
#guard branch "1 ? 2" == none
#guard branch "1 : 2" == none
#guard branch "1 ? (2 : 3)" == none
#guard branch "1 ? 1 : 1 / 0" == none
#guard branch "201112L >= 199901L && 0x10UL == 16u && 3LLU == 3ull" == some "Y\n"
#guard branch "1lL" == none
#guard branch "1 >" == none
#guard branch "((X)" == none
