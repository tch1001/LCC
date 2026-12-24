/-
  Runs the verified preprocessor on 0.c, 1.c, … of a directory, for
  tests/preprocess-random.py. An accepted text goes to 0.out, 1.out, …
-/
import LCC.Cparser.Preprocess

def main (args : List String) : IO Unit := do
  let [dir, count] := args | throw (.userError "usage: PreprocessRandom DIR COUNT")
  for i in [0:count.toNat!] do
    if let some text := LCC.Cparser.Preprocess.run {} (← IO.FS.readFile s!"{dir}/{i}.c") then
      IO.FS.writeFile s!"{dir}/{i}.out" text
