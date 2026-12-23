import LCC.Driver.Integration.ObjectLanguage
import LCC.Driver.Integration.SourceInput
import LCC.Cparser.ObjectDriverProof

namespace LCC.Integration.Source.ObjectTests

private def result (src candidate : String) (opts : Pipeline.Options := {}) (fuel := 256) :
    Option Int32 :=
  (Source.read objects opts fuel {} "file.i" src candidate).map Prod.snd

private def marked (src : String) := "# 101 \"other.h\"\n" ++ src
private def check (src : String) (r : Int32) : Bool := result src (marked src) == some r

private def pointers := include_str "../c/10_pointers.c"
private def globals := include_str "../c/13_globals_init.c"

#guard check (include_str "../c/01_return42.c") 42
#guard check (include_str "../c/08_recursion.c") 85
#guard check (include_str "../c/09_arrays.c") 90
#guard check pointers 26
#guard check (include_str "../c/12_struct_ptr.c") 42
#guard check globals 68
#guard check (include_str "../c/23_static_extern.c") 52
#guard check (include_str "../c/24_const_typedef_enum.c") 32
#guard check (include_str "../c/26_bubblesort.c") 22
#guard check (include_str "../c/31_func_ptr_table.c") 35
#guard check (include_str "../c/33_array2d.c") 20
#guard check (include_str "../c/35_logic_shortcircuit.c") 36
#guard (result pointers globals).isNone
#guard (result globals (marked globals) {flags := {main_function_name := "other"}}).isNone

/-- With the check of the transformations, the result of the text is the one
    of the unit that the driver gives to C2C. -/
example {opts fuel env name source candidate c r flags initial es ds ds' out}
    (i : Input objects opts fuel env name source candidate c r)
    (hr : Driver.FrontendHook.transformWithDebug flags initial es c.typed ds = .ok (out, ds'))
    (hc : Driver.FrontendHook.checkObjectTransforms flags initial es c.typed ds
      (Cparser.ElabProof.Objects.numbered c.typed)) :
    Cparser.CSemantics.Objects.runProgram fuel out.program
      (Cparser.ElabProof.Objects.numbered c.typed) = some r :=
  Driver.FrontendHook.transformWithDebug_objects_run hr hc (Nat.le_refl _) i.typed

#print axioms objects
#print axioms Input.typed_iff

end LCC.Integration.Source.ObjectTests
