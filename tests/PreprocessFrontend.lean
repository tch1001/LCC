import LCC.Driver.PreprocessProof

open LCC
open LCC.Driver.Preprocess

#print axioms checkedRun_sound

private def env : Cparser.Preprocess.Env :=
  { headers := [("\"config.h\"", "#define NAME answer\n#define INC(x) ((x)+1)\n")] }

private def exampleProgram : String :=
  "#include \"config.h\"\nstatic int NAME = INC(41);\nint main(void) {return NAME;}\n"

#guard match checkedRun env {} "preprocess.c" exampleProgram with
  | some (.ok (translation, diagnostics)) =>
    let (_, atoms, declAtom) := translation.toCallbackOutput
    diagnostics.num_errors == 0 && (Atoms.lookup atoms "NAME").isNone &&
      match Atoms.lookup atoms "answer" with
      | some id => LCC.C2C.atom_is_static declAtom id
      | none => false
  | _ => false

#guard (checkedRun {} {} "preprocess.c" exampleProgram).isNone
#guard match checkedRun {} {} "preprocess.c" "int main(\n" with
  | some (.error _) => true
  | _ => false
