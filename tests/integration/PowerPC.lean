import LCC.Driver.Integration.PowerPC
open LCC LCC.Integration

#print axioms PPC.sound
#print axioms PPC.compileBytes_sound

private def observePPC (cfg : PowerPC.Config) (body : String) : Option LCC.Int32 := do
  let source := "#define K 12\nint main(void) { " ++ body ++ " }\n"
  let image ← PPC.compile cfg {} "ppc.c" source
  let rs ← PowerPC.Encoding.runBytes image (fun _ => 0xbadface)
  return rs 3

#guard observePPC ⟨.ppc32, .linux⟩ "return (K - 5) * 6;" == some 42
#guard observePPC ⟨.ppc64, .eabi⟩ "return 42;" == some 42
#guard observePPC ⟨.e5500, .diab⟩ "return ~(-43);" == some 42
#guard observePPC ⟨.ppc32, .linux⟩ "return 1/0;" == none
#guard observePPC ⟨.ppc64, .linux⟩ "return sizeof(long);" == none
#guard observePPC ⟨.e5500, .eabi⟩ "int x=1; return x;" == none
