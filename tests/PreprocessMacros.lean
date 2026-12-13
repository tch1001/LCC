import LCC.Cparser.Preprocess.MacrosProof

open LCC.Cparser.Preprocess

#print axioms expand_sound
#print axioms Expands.normal

private def defs : Macros :=
  [ ("A", .object ["B"]), ("B", .object ["7"]), ("EMPTY", .object []),
    ("X", .function [] ["A"]), ("I", .function ["x"] ["x"]),
    ("ADD", .function ["x", "y"] ["(", "x", "+", "y", ")"]),
    ("DUP", .function ["x"] ["ADD", "(", "x", ",", "x", ")"]) ]
#guard expand defs [] 20 ["A", "EMPTY", "X", "(", ")"] == some ["7", "7"]
#guard expand defs [] 20 ["ADD","(","A",",","(","x",",","y",")",")"] ==
  some ["(", "7", "+", "(", "x", ",", "y", ")", ")"]
#guard expand defs [] 20 ["DUP","(","I","(","A",")",")"] ==
  some ["(", "7", "+", "7", ")"]
#guard expand defs [] 20 ["I","(","I","(","A",")",")"] == some ["7"]
#guard expand defs [] 20 ["I","(",")"] == some []
#guard expand defs [] 20 ["X","(","1",")"] == none
#guard expand defs [] 20 ["ADD","(","1",")"] == none
#guard expand defs [] 20 ["ADD","(","1",",","2"] == none
#guard expand defs [] 20 ["DUP"] == none
#guard expand defs [] 1 ["A"] == none
#guard expand [("R", .object ["R"])] [] 20 ["R"] == none
#guard expand [("R", .object ["Q"]), ("Q", .object ["R"])] [] 20 ["R"] == none
#guard expand [] [] 20 ["__FILE__"] == none
