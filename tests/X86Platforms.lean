import LCC.X86.PlatformSource

namespace LCC.X86_64.Tests

def mixed : Signature := ⟨[.Xfloat, .Xint, .Xsingle, .Xlong, .Xptr, .Xfloat],
  .Xfloat, {cc_default with cc_vararg := some 2}⟩

#guard loc_arguments .cygwin mixed =
  [.One (.R .X0), .One (.R .DX), .One (.R .X2), .One (.R .R9),
   .One (.S .Outgoing 0 .Tlong), .One (.S .Outgoing 2 .Tfloat)]
#guard loc_arguments .macos mixed =
  [.One (.R .X0), .One (.R .DI), .One (.R .X1), .One (.R .SI),
   .One (.R .DX), .One (.R .X2)]
#guard incomingOffset .cygwin 0 = 40
#guard incomingOffset .bsd 0 = 8
#guard !(calleeSave .linux .X6) && calleeSave .cygwin .X6
#guard vaListSize .macos = 24 ∧ vaListSize .cygwin = 8
#guard (options .macos).config.abi == "macos"
#guard (options .bsd).config.elfTarget
#guard !(options .cygwin).config.elfTarget

def fixupCode (sys : System) : Asm.code :=
  match (fixup sys mixed).run {} with
  | .ok (_, s) => s.current_code.reverse
  | .error _ => []

#guard fixupCode .macos = [.Pmovl_ri .RAX 3]
#guard fixupCode .cygwin = [.Pmovq_rf .RCX .XMM0, .Pmovq_rf .R8 .XMM2]

#print axioms platform_agreement
#print axioms arguments_acceptable
#print axioms registers_partition
#print axioms result_caller_save
#print axioms sysv_arguments
#print axioms reloc_agreement
#print axioms compileCsyntax_correct
#print axioms compilePreprocessed_spec
#print axioms compilePreprocessed_correct

def source := "
extern int bias;
extern int adjust(int);
double calc(double a, double b) { return (a - 3.25) * b; }
int func(int x) { return x < 0 ? adjust(x) - bias : adjust(x + bias); }
int main(void) { return func(6) + (int)calc(5.25, 4.0); }
"

def emitTest (dir : String) : IO Unit := do
  let tr := Driver.FrontendHook.run {} "sample.c" source
  let .ok (t, _) := tr | throw (IO.userError (String.join (Driver.FrontendHook.diagnosticLines tr)))
  let (p, atoms, decl) := t.toCallbackOutput
  match compileCsyntax .cygwin p atoms decl with
  | .ok _ => throw (IO.userError "Win64 received SysV code")
  | .error _ => pure ()
  for sys in [Target.X86_64System.linux, .bsd, .macos] do
    match compileCsyntax sys p atoms decl with
    | .error msg => throw (IO.userError msg)
    | .ok out =>
      if sys = .macos then
        unless out.text.contains "_bias@GOTPCREL" && out.text.contains "_adjust" &&
            !(out.text.contains ".note.GNU-stack") do
          throw (IO.userError s!"missing Mach-O symbol or relocation\n{out.text}")
      else
        unless out.text.contains "func:" && out.text.contains ".note.GNU-stack" do
          throw (IO.userError s!"missing ELF metadata\n{out.text}")
      IO.FS.writeFile (dir ++ "/" ++ (target sys).key.system ++ ".s") out.text

end LCC.X86_64.Tests

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "missing test output directory")
  LCC.X86_64.Tests.emitTest dir
