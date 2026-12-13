/-
  LCC — Lean C Compiler
  GNU/ELF text output for the IA32 leaf subset. Assembly and execution by
  system tools remain outside the formal semantics.
-/
import LCC.X86_32.Lower
import LCC.X86.TargetPrinter

namespace LCC.X86_32

def Arithmetic.text : Arithmetic → String
  | .addl => "addl\t%ecx, %eax"
  | .subl => "subl\t%ecx, %eax"
  | .imull => "imull\t%ecx, %eax"
  | .andl => "andl\t%ecx, %eax"
  | .orl => "orl\t%ecx, %eax"
  | .xorl => "xorl\t%ecx, %eax"
  | .addss => "addss\t%xmm1, %xmm0"
  | .subss => "subss\t%xmm1, %xmm0"
  | .mulss => "mulss\t%xmm1, %xmm0"
  | .divss => "divss\t%xmm1, %xmm0"
  | .addsd => "addsd\t%xmm1, %xmm0"
  | .subsd => "subsd\t%xmm1, %xmm0"
  | .mulsd => "mulsd\t%xmm1, %xmm0"
  | .divsd => "divsd\t%xmm1, %xmm0"

def Insn.text : Insn → String
  | .constA n => s!"movl\t${I32.signed n}, %eax"
  | .constD n => s!"movl\t${I32.signed n}, %edx"
  | .loadA n => s!"movl\t{4*n}(%esp), %eax"
  | .loadD n => s!"movl\t{4*n}(%esp), %edx"
  | .loadS n => s!"movss\t{4*n}(%esp), %xmm0"
  | .loadF n => s!"movsd\t{4*n}(%esp), %xmm0"
  | .storeA => "movl\t%eax, (%esp)"
  | .storeD => "movl\t%edx, 4(%esp)"
  | .storeS => "movss\t%xmm0, (%esp)"
  | .storeF => "movsd\t%xmm0, (%esp)"
  | .loadC => "movl\t(%esp), %ecx"
  | .reloadS => "movss\t(%esp), %xmm1"
  | .reloadF => "movsd\t(%esp), %xmm1"
  | .flds => "flds\t(%esp)"
  | .fldl => "fldl\t(%esp)"
  | .sub8 => "subl\t$8, %esp"
  | .add8 => "addl\t$8, %esp"
  | .loadHighC => "movl\t4(%esp), %ecx"
  | .adcD => "adcl\t%ecx, %edx"
  | .sbbD => "sbbl\t%ecx, %edx"
  | .andD => "andl\t%ecx, %edx"
  | .orD => "orl\t%ecx, %edx"
  | .xorD => "xorl\t%ecx, %edx"
  | .cmpl => "cmpl\t%ecx, %eax"
  | .setcc c => s!"set{TargetPrinter.name_of_condition c}\t%al\n\tmovzbl\t%al, %eax"
  | .setccC c => s!"set{TargetPrinter.name_of_condition c}\t%cl\n\tmovzbl\t%cl, %ecx"
  | .comiss => "comiss\t%xmm1, %xmm0"
  | .comisd => "comisd\t%xmm1, %xmm0"
  | .comissRev => "comiss\t%xmm0, %xmm1"
  | .comisdRev => "comisd\t%xmm0, %xmm1"
  | .imulD => "imull\t%ecx, %edx"
  | .imulC => "imull\t%eax, %ecx"
  | .addD => "addl\t%ecx, %edx"
  | .mulAC => "mull\t%ecx"
  | .negA => "negl\t%eax"
  | .adcZeroD => "adcl\t$0, %edx"
  | .negD => "negl\t%edx"
  | .notA => "notl\t%eax"
  | .notD => "notl\t%edx"
  | .cltd => "cltd"
  | .movzbl => "movzbl\t%al, %eax"
  | .movsbl => "movsbl\t%al, %eax"
  | .movzwl => "movzwl\t%ax, %eax"
  | .movswl => "movswl\t%ax, %eax"
  | .cvtsd2ss => "cvtsd2ss\t%xmm0, %xmm0"
  | .cvtss2sd => "cvtss2sd\t%xmm0, %xmm0"
  | .cvtsi2sd => "cvtsi2sd\t%eax, %xmm0"
  | .cvtsi2ss => "cvtsi2ss\t%eax, %xmm0"
  | .arith op => op.text

def validSymbol (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun x => x.isAlphanum || x == '_')

def Function.text (f : Function) (name : String) : String :=
  s!"\t.text\n\t.p2align\t4\n\t.globl\t{name}\n\t.type\t{name}, @function\n{name}:\n" ++
  String.join (f.body.map fun i => "\t" ++ i.text ++ "\n") ++
  s!"\tret\n\t.size\t{name}, .-{name}\n\t.section\t.note.GNU-stack,\"\",@progbits\n"

def emit (target : Target) (name : String) (f : Cminor.Function) : Option String := do
  guard (validSymbol name)
  let g ← compileTarget target f
  return g.text name

theorem emit_spec {t : Target} {name text : String} {f : Cminor.Function}
    (h : emit t name f = some text) :
    validSymbol name = true ∧ ∃ sys : System, t = .x86_32 sys ∧
      ∃ g, compile f = some g ∧ text = Function.text g name := by
  unfold emit guard at h
  split at h <;> try contradiction
  rename_i hn
  obtain ⟨g, hg, ht⟩ := Option.bind_eq_some_iff.mp (show
    (compileTarget t f).bind (fun g => some (g.text name)) = some text from h)
  obtain ⟨sys, hs, hc⟩ := compileTarget_domain hg
  exact ⟨hn, sys, hs, g, hc, (Option.some.inj ht).symm⟩

end LCC.X86_32
