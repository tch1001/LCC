/- Run with lake env lean tests/AArch64Machine.lean

   Axioms of the theorems about the A64 machine, and encodings of single
   instructions against words that LLVM's assembler produces for the text in
   the comments. -/
import LCC.AArch64.Overflow
import LCC.AArch64.SafeEnding
import LCC.AArch64.ExecutableUnits
import LCC.AArch64.LinuxPages
import LCC.AArch64.Machine.CopyStep
import LCC.AArch64.Machine.VolatileStep

namespace LCC.AArch64

#print axioms Machine.decode_encode
#print axioms Machine.instruction_step
#print axioms Machine.copy_step
#print axioms Machine.extra_step
#print axioms Machine.vload_step
#print axioms Machine.vstore_step
#print axioms Machine.machine_forward
#print axioms Machine.load_loaded
#print axioms MachineBackend.machine_backward
#print axioms MachineBackend.behavior_improves
#print axioms MachineBackend.same_behaviors
#print axioms MachineBackend.compile_correct
#print axioms MachineBackend.compile_behavior
#print axioms MachineBackend.closed_behavior
#print axioms MachineCompiler.transf_c_program_correct
#print axioms MachineCompiler.transf_c_units_correct
#print axioms MachineCompiler.closed_correct
#print axioms MachineCompiler.refines
#print axioms MachineCompiler.closed_refines
#print axioms MachineCompiler.launch_correct
#print axioms MachineCompiler.calls_refines
#print axioms Machine.systemCalls_faithful
#print axioms MachineCompiler.process_correct
#print axioms Machine.stubs_faithful
#print axioms Machine.running_backward
#print axioms Machine.Elf.started_launch
#print axioms Machine.Elf.returned
#print axioms Executable.executable_main
#print axioms Executable.hosted_correct
#print axioms Executable.hosted_same
#print axioms Executable.executable_correct
#print axioms Executable.executable_run
#print axioms Executable.executable_safe
#print axioms Expand.touches_run
#print axioms Expand.mach_determinate
#print axioms Machine.ending_backward
#print axioms Machine.less_rights
#print axioms Machine.stuck_only
#print axioms Executable.overflow_faults
#print axioms Executable.executable_resize
#print axioms Executable.executable_overflow
#print axioms Executable.overflow_safe
#print axioms Machine.Step.restrict
#print axioms Follow.follow_behaves
#print axioms Executable.overflow_mach
#print axioms Executable.overflow_run
#print axioms Executable.units_correct
#print axioms Executable.units_overflow
#print axioms Executable.executable_defined
#print axioms Executable.overflow_defined
#print axioms Machine.exec_writes
#print axioms Machine.exec_reads
#print axioms Machine.malloc_memory
#print axioms Machine.malloc_done
#print axioms Machine.heap_simulation
#print axioms Machine.heap_full
#print axioms Machine.heap_forward
#print axioms Executable.executable_heap
#print axioms Executable.heap_defined
#print axioms Executable.units_heap
#print axioms Follow.follow_process
#print axioms Executable.heap_counted
#print axioms Executable.heap_mach
#print axioms Executable.executable_heap_overflow
#print axioms Executable.units_heap_overflow
#print axioms Executable.heap_overflow_defined
#print axioms Machine.more_rights
#print axioms Executable.linux_correct
#print axioms Executable.linux_defined
#print axioms Executable.linux_overflow
#print axioms Executable.linux_units
#print axioms Executable.linux_heap
#print axioms Executable.pages_rights
#print axioms Executable.linux_run
#print axioms Executable.linux_heap_run
#print axioms Machine.Elf.maps_one
#print axioms Executable.linux_units_heap
#print axioms Executable.linux_overflow_signal
#print axioms Executable.linux_units_signal
#print axioms Executable.linux_heap_signal
#print axioms Executable.linux_units_heap_signal
#print axioms Executable.executable_pages
#print axioms Executable.linux_rights
#print axioms Executable.linux_process
#print axioms Executable.linux_units_process
#print axioms Executable.linux_heap_process
#print axioms Executable.linux_units_heap_process
#print axioms Machine.Elf.starts
#print axioms Executable.executable_starts
#print axioms Executable.heap_starts
#print axioms Executable.units_starts
#print axioms Executable.units_heap_starts
#print axioms Executable.linux_process_run
#print axioms Executable.linux_heap_process_run
#print axioms Executable.executable_margin
#print axioms Executable.heap_margin
#print axioms Executable.units_margin
#print axioms Executable.units_heap_margin
#print axioms Executable.linux_program
#print axioms Executable.linux_heap_program
#print axioms Executable.linux_units_program
#print axioms Executable.linux_units_heap_program
#print axioms Executable.linux_wide
#print axioms Executable.linux_bounded
#print axioms Executable.linux_bounded_defined
#print axioms Executable.linux_units_bounded
#print axioms Executable.linux_full
#print axioms Executable.linux_heap_bounded
#print axioms Executable.linux_units_heap_bounded
#print axioms Executable.linux_bounded_exists
#print axioms Executable.linux_heap_bounded_exists
#print axioms Executable.linux_heap_bounded_defined
#print axioms Executable.linux_units_process_run
#print axioms Executable.linux_units_heap_process_run
#print axioms Executable.linux_program_exists
#print axioms Executable.linux_heap_program_exists

namespace Machine
open Asm

def nowhere : Env := ⟨[], 0x1000, fun _ => none, fun _ _ => none⟩
def words (i : Instruction) : Option (List Word) := (lower nowhere 0x1000 i).map (·.map Inst.encode)

-- add x0, x1, x2, lsl #3; sub w5, w6, #2748, lsl #12; madd x0, x1, x2, x3; umulh x9, x10, x11
#guard words (.Padd .X .X0 (.RR0 .X1) .X2 (.SOlsl 3)) == some [0x8b020c20#32]
#guard words (.Psubimm .W (.RR1 .X5) (.RR1 .X6) (0xabc * 4096)) == some [0x516af0c5#32]
#guard words (.Pmadd .X .X0 .X1 .X2 (.RR0 .X3)) == some [0x9b020c20#32]
#guard words (.Pumulh .X9 .X10 .X11) == some [0x9bcb7d49#32]
-- ldr x3, [sp, #32760]; str w4, [x5, w6, sxtw #2]; ldursh w1, [x2, #-3]; ldrb w1, [x2], #255
#guard words (.Pldrx .X3 (.ADimm .XSP 32760)) == some [0xf97fffe3#32]
#guard words (.Pstrw .X4 (.ADsxt (.RR1 .X5) .X6 2)) == some [0xb826d8a4#32]
#guard words (.Pldrsh .W .X1 (.ADimm (.RR1 .X2) (-3))) == some [0x78dfd041#32]
#guard words (.Pldrb .W .X1 (.ADpostincr (.RR1 .X2) 255)) == some [0x384ff441#32]
-- ldp x29, x30, [sp], #16; stp x29, x30, [sp, #-512]!
#guard words (.Pldp .X29 .X30 (.ADpostincr .XSP 16)) == some [0xa8c17bfd#32]
#guard words (.Pstp .X29 .X30 (.ADpreincr .XSP (-512))) == some [0xa9a07bfd#32]
-- and x1, x2, #0x5555555555555555; orr w1, w2, #0xff00ff; movk x7, #4660, lsl #48
#guard words (.Pandimm .X .X1 (.RR0 .X2) 0x5555555555555555) == some [0x9200f041#32]
#guard words (.Porrimm .W .X1 (.RR0 .X2) 0xff00ff) == some [0x32009c41#32]
#guard words (.Pmovk .X .X7 4660 48) == some [0xf2e24687#32]
-- sbfiz x1, x2, #3, #7; ubfx w1, w2, #3, #7; cset w3, hi; csel x1, x2, x3, le
#guard words (.Psbfiz .X .X1 .X2 3 7) == some [0x937d1841#32]
#guard words (.Pubfx .W .X1 .X2 3 7) == some [0x53032441#32]
#guard words (.Pcset .X3 .TChi) == some [0x9a9f97e3#32]
#guard words (.Pcsel .X1 .X2 .X3 .TCle) == some [0x9a83d041#32]
-- rev16 w4, w5; clz x6, x7; udiv w1, w2, w3
#guard words (.Prev16 .W .X4 .X5) == some [0x5ac004a4#32]
#guard words (.Pclz .X .X6 .X7) == some [0xdac010e6#32]
#guard words (.Pudiv .W .X1 .X2 .X3) == some [0x1ac30841#32]
-- fmov d1, #1.5; fmadd d0, d1, d2, d3; fcvtzs x0, d5; ucvtf s1, w2; fcmp s3, #0.0
#guard words (.Pfmovimmd .D1 (Float.of_bits 0x3ff8000000000000)) == some [0x1e6f1001#32]
#guard words (.Pfmadd .D .D0 .D1 .D2 .D3) == some [0x1f420c20#32]
#guard words (.Pfcvtzs .X .D .X0 .D5) == some [0x9e7800a0#32]
#guard words (.Pucvtf .S .W .D1 .X2) == some [0x1e230041#32]
#guard words (.Pfcmp0 .S .D3) == some [0x1e202068#32]
-- ret; blr x16
#guard words (.Pret .X30) == some [0xd65f03c0#32]
#guard words (.Pblr .X16 ⟨[], .Xvoid, cc_default⟩) == some [0xd63f0200#32]

/-- Every encoding is decoded again (`decode_encode`); other words are refused. -/
def refused : List Word := [0x00000000#32, 0xffffffff#32, 0x4e208400#32, 0xd4000001#32, 0xb8bfc000#32]
#guard refused.all fun w => (decode w).isNone

/-! ## `malloc` -/

-- mov x1, #1<<36; ldr x2, [x1]; add x3, x0, #31; orr x3, xzr, x3, lsr #4; add x3, x2, x3, lsl #4;
-- orr x4, x0, x3; orr x4, xzr, x4, lsr #30; cmp x4, #0; csel x4, x1, xzr, eq; str x3, [x4];
-- add x0, x1, x2; add x0, x0, #16; ret
#guard mallocCode == [0xd2c00201#32, 0xf9400022#32, 0x91007c03#32, 0xaa4313e3#32, 0x8b031043#32, 0xaa030004#32, 0xaa447be4#32,
  0xf100009f#32, 0x9a9f0024#32, 0xf9000083#32, 0x8b020020#32, 0x91004000#32, 0xd65f03c0#32]

/-- `malloc` with argument `n`, when `used` bytes are in use: the result and
    the new number of bytes. -/
def mallocs (used n : Nat) : Option (Nat × Nat) :=
  let code := look (storeWords ∅ 0x1000 mallocCode)
  let s : MState := { x := fun r => if r = 0 then BitVec.ofNat 64 n else if r = 30 then 0x2000 else 0, sp := 0, pc := 0x1000, d := fun _ => 0
                      flags := ⟨false, false, false, false⟩, mem := writeBytes code arena 8 (BitVec.ofNat 64 used) }
  ((List.range 13).foldlM (fun s _ => if fetch s = mallocStore.encode ∧ s.x 4 = 0 then none else advance s) s).map fun s =>
    ((s.x 0).toNat - heapBase, (cellOf s.mem).toNat)

#guard mallocs 0 0 == some (16, 16)
#guard mallocs 0 1 == some (16, 32)
#guard mallocs 64 48 == some (80, 128)
#guard mallocs 64 49 == some (80, 144)
#guard mallocs 0 (2 ^ 30 - 32) == some (16, 2 ^ 30 - 16)
#guard mallocs 0 (2 ^ 30 - 31) == none
#guard mallocs (2 ^ 30 - 48) 16 == some (2 ^ 30 - 32, 2 ^ 30 - 16)
#guard mallocs (2 ^ 30 - 48) 17 == none
#guard mallocs 0 (2 ^ 64 - 1) == none

/-! ## A loaded program -/

/-- `int main(void) { int n = 10, s = 0; do s += n; while (--n); return s; }` -/
def sum : Asm.Function where
  fn_sig := ⟨[], .Xint, cc_default⟩
  fn_code := [.Pmovz .W .X1 10 0, .Pmovz .W .X0 0 0, .Plabel .xH, .Padd .W .X0 (.RR0 .X0) .X1 .SOnone,
    .Psubimm .W (.RR1 .X1) (.RR1 .X1) 1, .Pcbnz .W .X1 .xH, .Pret .X30]

def program : Asm.Program where
  prog_defs := [(.xH, .Gfun (.Internal sum))]
  prog_public := [.xH]
  prog_main := .xH

def runFor (fuel : Nat) (s : MState) : Option Int32 :=
  match fuel with
  | 0 => none
  | fuel + 1 => if s.pc = Caller.address then some ((s.x 0).setWidth 32) else (advance s).bind (runFor fuel)

#guard ((load program (fun _ => 8) 0x400000 16).bind fun r => runFor 100 r.start) == some 55

-- bl 0x400100; mov x8, #94; svc #0
#guard Elf.startWords 0x4000e8 0x400100 == [0x94000006#32, 0xd2800bc8#32, 0xd4000001#32]

/-! ## Unpredictable words

The field of the third operand of SMULH and UMULH is 31; with another value
the manual leaves the result open, and so does the machine. The assemblers
write 31 (`tests/aarch64-forms.py`), and so does the compiler. -/

-- smulh x0, x1, x2 and the same word with 3 in the field
#guard (decode 0x9b427c20#32).map (·.encode) == some 0x9b427c20#32
#guard decode 0x9b427c20#32 == some (.mul .smulh 2 31 1 0)
#guard decode 0x9b420c20#32 == some (.mul .smulh 2 3 1 0)
example (s : MState) : (exec (.mul .smulh 2 31 1 0) s).isSome = true := rfl
example (s : MState) : exec (.mul .smulh 2 3 1 0) s = none := rfl
example (s : MState) : exec (.mul .umulh 2 0 1 0) s = none := rfl
example (s : MState) : (exec (.mul (.madd true) 2 3 1 0) s).isSome = true := rfl

end Machine
end LCC.AArch64
