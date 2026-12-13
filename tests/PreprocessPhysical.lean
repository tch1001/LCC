import LCC.Cparser.Preprocess.PhysicalProof

open LCC.Cparser.Preprocess

#print axioms physical_iff
#guard physical "" == some []
#guard physical "??=d??/\r\nefine X ??(1??)\r\n" == some "#define X [1]\n".toList
#guard physical "???/\nx\n" == some "?x\n".toList
#guard physical "\\\\\n\n" == some "\\\n".toList
#guard physical "x??/\n" == none
#guard physical "\r" == none
#guard physical "a\rb\n" == none
#guard physical "incomplete" == none
#guard physical "x\x00\n" == none
#guard physical "é\n" == some "é\n".toList
#guard physical "\x7f\n" == none
