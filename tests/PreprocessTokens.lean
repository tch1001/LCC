import LCC.Cparser.Preprocess.TokensProof

open LCC.Cparser.Preprocess

#print axioms tokens_sound
#guard tokens "" == some []
#guard tokens "foo/**/bar\n" == some ["foo", " ", "bar", "\n"]
#guard tokens "ab/*\n*/cd//\\\nstill hidden\n" == some ["ab", " ", "cd", " ", "\n"]
#guard tokens "/*/\n" == none
#guard tokens "L'/'u8\"/*\\\"*/\"\n" == some ["L'/'", "u8\"/*\\\"*/\"", "\n"]
#guard tokens "\"bad\n\"\n" == none
#guard tokens "a<<=b>>=c...d<%%><::>e->f--g\n" ==
  some ["a","<<=","b",">>=","c","...","d","<%","%>","<:",":>","e","->","f","--","g","\n"]
#guard tokens "%:%: +++ 0x1p+2 .1E-2 0xe 12ULL 0e++2\n" ==
  some ["%:%:"," ","++","+"," ","0x1p+2"," ",".1E-2"," ","0xe"," ","12ULL"," ","0e+","+","2","\n"]
#guard tokens "??=de??/\nfine X(x) x\n" ==
  some ["#","define"," ","X","(","x",")"," ","x","\n"]
#guard tokens "x @ y\n" == none
#guard tokens "/* § ✓ */x// λ\n" == some [" ", "x", " ", "\n"]
#guard tokens "é\n" == none
#guard tokens "u8\"é\"\n" == none
#guard tokens "L'λ'\n" == none
#guard tokens "#define 你好 x\n" == none
