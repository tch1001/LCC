/- Dependency audit, decoder and execution examples, and hand-assembled
   functions which the static certificate has to reject. -/
import LCC.X86.Binary.Calls.Visit
import LCC.X86.Binary.Calls.Image
import LCC.X86.Binary.Calls.ImageExternal
import LCC.X86.AsmexpandProof.Library
import LCC.X86.Binary.Calls.Functions
import LCC.X86.Binary.Calls.Allocator
import LCC.X86.Binary.Calls.Strings
import LCC.X86.Binary.Calls.Perform
import LCC.X86.Binary.Calls.Loader
open LCC LCC.Binary LCC.Binary.Calls LCC.Asm

#print axioms decode_append
#print axioms Run.unique
#print axioms lower_sound
#print axioms Fn.sound_sound
#print axioms Match.advance
#print axioms Path.follow
#print axioms contents_memory
#print axioms Linked.begins
#print axioms Linked.completes
#print axioms Linked.inhabited
#print axioms Linked.visits
#print axioms check_sound
#print axioms check_terminates
#print axioms checkImage_sound
#print axioms checkImage_terminates
#print axioms checkImage_inhabited
#print axioms Completes.iff_run
#print axioms depthOf_sound
#print axioms Table.site
#print axioms trace_occurrence
#print axioms check_inhabited
#print axioms compare_longs_rel
#print axioms compare_clean_rel
#print axioms Active.write
-- Ranges of data of active frames in registers: kept by a store into such data, and what an access through one finds.
#print axioms Active.stays
#print axioms Wide.aimed
#print axioms Wide.take
#print axioms Facts.pair_step
#print axioms guarded_sound
#print axioms survey_safe
#print axioms checkRun_sound
#print axioms checkRun_terminates
#print axioms checkRun_inhabited
#print axioms checkImageRun_sound
#print axioms checkImageRun_terminates
#print axioms checkImageRun_inhabited
#print axioms External.terminates
#print axioms checkImage_answers
#print axioms checkImageWith_sound
#print axioms checkImageWith_terminates
#print axioms checkImageWith_inhabited
#print axioms Answers.unique
#print axioms AsmexpandProof.Open.meaning_iff
#print axioms Env.Good.means
#print axioms Facts.constant_step
#print axioms Facts.anyV_step
#print axioms Facts.table_step
#print axioms wiped_exec
#print axioms Certified.aware
#print axioms compare_floats_rel
#print axioms to_bits_neg
#print axioms Scene.moves
#print axioms Facts.string_step
#print axioms copied_sound
#print axioms fairPair_sound
#print axioms Image.Table.recalls
#print axioms checkImageRaw_answers
#print axioms checkImageRawWith_terminates
#print axioms checkImageRaw_inhabited
#print axioms checkImageRawWith_inhabited
#print axioms Entered.arguments
#print axioms Entered.answered
#print axioms Coherent.obeys
#print axioms console_coherent
#print axioms consistent_sound
#print axioms Answers.console
#print axioms unsigned_run
#print axioms truncation_run
#print axioms Waits.assisted
#print axioms AsmexpandProof.Open.allocate_iff
#print axioms AsmexpandProof.Open.release_sem
#print axioms Entered.provided
#print axioms Entered.released
#print axioms External.Path.answers
#print axioms Answers.always
#print axioms provide_provided
#print axioms Coherent.manages
#print axioms shareable_sound
#print axioms Answers.allocator
#print axioms Scene.pours
#print axioms Entered.covered
#print axioms checkImageServed_terminates
#print axioms checkImageWrites_terminates
#print axioms Seen.strings_same
#print axioms Wanted.obeys
#print axioms Answers.strings
-- The premise about the start, on the executable file alone: memory as a
-- loader leaves it gives `Caller`, and such states exist.
-- `Loaded.expected`, which tests/binary-loaded.sh compares with real
-- processes, is exactly what `Loaded` says.
#print axioms Loaded.expects
#print axioms Loaded.of_expected
#print axioms Loaded.plain
#print axioms Loaded.data
#print axioms Image.Table.boots
#print axioms Loaded.exists
#print axioms Booted.exists
#print axioms checkImage_boots
#print axioms checkImageRun_boots
#print axioms checkImageRaw_boots
#print axioms checkImageServed_boots
#print axioms checkImageRaw_runs
#print axioms checkImageServed_runs
-- The same with a library that exists (`Performs`), and states with an
-- arena to start from.
#print axioms checkImageRaw_starts
#print axioms checkImageRawWith_starts
#print axioms checkImageWrites_starts
#print axioms Booted.arena
#print axioms Image.Table.bootable
#print axioms checkImageRaw_bootable
#print axioms checkImageServed_bootable
-- Any free region apart from the segments and the stack region is an arena.
#print axioms Image.Table.arena
#print axioms checkImageRaw_arena
#print axioms checkImageServed_arena
-- Everything in one statement.
#print axioms checkImageRaw_launches
#print axioms checkImageRawWith_launches
#print axioms checkImageWrites_launches
#print axioms Performs.always
#print axioms checkImageRaw_performs
#print axioms checkImageRawWith_performs
#print axioms checkImageWrites_performs
#print axioms checkImageServed_arranged

/-! ## External functions which exist -/

private def imported (a : Nat) (name : String) (args : List Xtype) (res : Xtype := .Xint) : Calls.Import :=
  ⟨.xH,.xH,a,name,⟨args,res,cc_default⟩,none⟩
#guard consistent [imported 4096 "puts" [.Xptr],imported 4112 "write" [.Xint,.Xptr,.Xlong] .Xlong]
#guard consistent [imported 4096 "printf" [.Xptr],imported 4096 "printf" [.Xptr,.Xfloat,.Xint]]
#guard !consistent [imported 4096 "write" [.Xint,.Xptr,.Xlong],imported 4096 "write" [.Xint,.Xptr,.Xint]] -- 32 or 64 bits
#guard !consistent [imported 4096 "strlen" [.Xptr],imported 4096 "strlen" [.Xptr] .Xlong]
#guard !consistent [imported 4096 "puts" [.Xptr],imported 4096 "strlen" [.Xptr]] -- one entry for two functions
#guard !consistent [imported 4096 "printf" [.Xptr,.Xany64]]
private def heap := [imported 4096 "malloc" [.Xlong] .Xptr,imported 4112 "free" [.Xptr] .Xvoid,imported 4128 "puts" [.Xptr]]
#guard shareable heap && !consistent heap
#guard !shareable (imported 4128 "malloc" [.Xlong] .Xptr :: heap)
#guard composable (imported 4144 "sprintf" [.Xptr,.Xptr,.Xint] :: imported 4144 "sprintf" [.Xptr,.Xptr] ::
  imported 4160 "memcpy" [.Xptr,.Xptr,.Xlong] .Xptr :: heap)
#guard composable [imported 4096 "snprintf" [.Xptr,.Xlong,.Xptr],imported 4096 "snprintf" [.Xptr,.Xlong,.Xptr,.Xfloat]]
#guard !composable [imported 4096 "snprintf" [.Xptr,.Xlong,.Xptr],imported 4096 "snprintf" [.Xptr,.Xint,.Xptr]]
#guard !composable [imported 4096 "memset" [.Xptr,.Xint,.Xlong] .Xptr,imported 4096 "memset" [.Xptr,.Xint,.Xint] .Xptr]
#guard !composable [imported 4096 "memcpy" [.Xptr,.Xptr,.Xlong] .Xptr,imported 4096 "memmove" [.Xptr,.Xptr,.Xlong] .Xptr]
-- Pieces are written one after the other, from the words of the arguments.
#guard (let mm := pour [16,32] [(0,2,.bytes [7,8]),(1,-1,.copy 0 2 2)] fun a => a
  (List.range 6).map (mm <| 15 + ·) == [15,16,17,7,8,20] && (List.range 4).map (mm <| 30 + ·) == [30,7,8,33])

/-! ## Decoder -/

private def dec (bs : Bytes) := decode.run bs
#guard dec [0xe8,0xfb,0xff,0xff,0xff] == some ⟨5,.call (-5)⟩
#guard dec [0xc3] == some ⟨1,.ret⟩
#guard dec [0x48,0x81,0xec,0,1,0,0] == some ⟨7,.alu true .sub 4 (.imm 256)⟩
#guard dec [0x48,0x83,0xec,0x80] == some ⟨4,.alu true .sub 4 (.imm (-128))⟩
#guard dec [0x4c,0x89,0x6c,0x24,0x18] == some ⟨5,.store true ⟨some 4,none,24⟩ 13⟩
#guard dec [0x8b,0x84,0x24,0,1,0,0] == some ⟨7,.load false 0 ⟨some 4,none,256⟩⟩
#guard dec [0x44,0x8b,0x48,0xff] == some ⟨4,.load false 9 ⟨some 0,none,-1⟩⟩
#guard dec [0x49,0xf7,0xf0] == some ⟨3,.divPair true false 8⟩
#guard dec [0xeb,0xfe] == some ⟨2,.jmp none (-2)⟩
#guard dec [0x0f,0x84,0,0,0,0x80] == some ⟨6,.jmp (some 4) (-2147483648)⟩
#guard (dec [0xe8,0,0,0]).isNone                -- truncated displacement
#guard dec [0xff,0xe0] == some ⟨2,.jmpReg 0⟩
#guard dec [0x41,0xff,0xd3] == some ⟨3,.callReg 11⟩
#guard (dec [0xff,0x20]).isNone                 -- indirect jump through memory
#guard (dec [0xff,0xd8]).isNone                 -- far call
#guard (dec [0xc2,8,0]).isNone                  -- RET with a pop count
#guard (dec [0x66,0x83,0xec,0x10]).isNone       -- 16-bit operand
#guard (dec [0xf0,0x01,0x04,0x24]).isNone       -- LOCK
#guard (dec [0x64,0x48,0x8b,0x04,0x25,0x28,0,0,0]).isNone -- FS segment
-- Relative to RIP, never through RBP. Byte and halfword moves name the
-- low byte of SPL to DIL with a REX prefix only.
#guard dec [0x8b,0x05,0xfa,0xff,0xff,0xff] == some ⟨6,.rip (.load .b4 false 0) (-6)⟩
#guard dec [0x48,0x89,0x0d,1,0,0,0] == some ⟨7,.rip (.store .b8 1) 1⟩
#guard dec [0x48,0x8d,0x35,0,1,0,0] == some ⟨7,.rip (.lea 6) 256⟩
#guard dec [0x0f,0xbe,0x04,0x08] == some ⟨4,.move (.load .b1 true 0) ⟨some 0,some (1,1),0⟩⟩
#guard dec [0x40,0x88,0x37] == some ⟨3,.move (.store .b1 6) ⟨some 7,none,0⟩⟩
#guard (dec [0x88,0x37]).isNone                 -- DH
#guard dec [0x66,0x89,0x08] == some ⟨3,.move (.store .b2 1) ⟨some 0,none,0⟩⟩
#guard (dec [0x8b,0x05,0,0,0]).isNone           -- truncated displacement

-- Scalar floating point, and 64-bit operations with an operand in memory.
#guard dec [0x0f,0xc9] == some ⟨2,.unary false .swap 1⟩
#guard dec [0x49,0x0f,0xc8] == some ⟨3,.unary true .swap 8⟩
#guard (dec [0x66,0x0f,0xc8]).isNone             -- the result of BSWAP on 16 bits is undefined
#guard reversed (0x0102030405060708#64) == 0x0807060504030201#64 && reversed (0x01020304#32) == 0x04030201#32
#guard dec [0x66,0x0f,0x28,0xc1] == some ⟨4,.vector (.copy 0 1)⟩
#guard dec [0xf2,0x0f,0x58,0xc1] == some ⟨4,.vector (.arith true .add 0 1)⟩
#guard dec [0xf3,0x45,0x0f,0x5e,0xc1] == some ⟨5,.vector (.arith false .div 8 9)⟩
#guard dec [0x66,0x0f,0x2f,0xc1] == some ⟨4,.vector (.compare true 0 1)⟩
#guard dec [0xf2,0x48,0x0f,0x2c,0xc1] == some ⟨5,.vector (.toInt true true 0 1)⟩
#guard dec [0xf3,0x0f,0x2a,0xc1] == some ⟨4,.vector (.ofInt false false 0 1)⟩
#guard (dec [0xf2,0x48,0x0f,0x2d,0xc1]).isNone   -- conversion with rounding
#guard (dec [0x66,0x0f,0x58,0xc1]).isNone        -- packed addition
#guard (dec [0xf2,0xf3,0x0f,0x58,0xc1]).isNone   -- two prefixes
#guard dec [0x48,0x03,0x05,0,1,0,0] == some ⟨7,.constant (some .add) 0 256⟩
#guard dec [0x48,0x0f,0xaf,0x0d,0,1,0,0] == some ⟨8,.constant none 1 256⟩
#guard dec [0x66,0x0f,0x2e,0x05,0,1,0,0] == some ⟨8,.constantV none 0 256⟩
#guard dec [0xf2,0x0f,0x5c,0x05,0,1,0,0] == some ⟨8,.constantV (some .sub) 0 256⟩
#guard dec [0x66,0x0f,0xef,0xc0] == some ⟨4,.vector (.xor 0 0)⟩
-- 32-bit operands and other prefixes are refused.
#guard dec [0x0f,0x2e,0x05,0,1,0,0] == none
#guard dec [0xf3,0x0f,0x5c,0x05,0,1,0,0] == none
#guard dec [0x0f,0xef,0xc0] == none
#guard (dec [0x03,0x05,0,1,0,0]).isNone          -- 32 bits
#guard (dec [0x48,0x03,0x06]).isNone             -- through a register

-- String moves.
#guard dec [0x66,0x8b,0x4a,8] == some ⟨4,.move (.merge .b2 1) ⟨some 2,none,8⟩⟩
#guard dec [0x8a,0x0a] == some ⟨2,.move (.merge .b1 1) ⟨some 2,none,0⟩⟩
#guard dec [0x8a,0x22] == none                                 -- AH
#guard dec [0x40,0x8a,0x22] == some ⟨3,.move (.merge .b1 4) ⟨some 2,none,0⟩⟩
#guard dec [0xf3,0xa5] == some ⟨2,.movs true .b4⟩
#guard dec [0x66,0xa5] == some ⟨2,.movs false .b2⟩
#guard dec [0xa4] == some ⟨1,.movs false .b1⟩
#guard (dec [0xf2,0xa5]).isNone                 -- REPNE
#guard (dec [0xf3,0x48,0xa5]).isNone            -- 64-bit elements
#guard (dec [0x67,0xa4]).isNone                 -- 32-bit addresses
#guard (dec [0xf3,0xaa]).isNone                 -- STOS

/-! ## Machine steps -/

private def state (code : Bytes) (regs : List (Reg × Word) := []) : Calls.State :=
  ⟨0x1000,fun r => (regs.lookup r).getD (if r = 4 then 0x8000 else 0),fun _ => false,
    write (fun _ => 0) 0x1000 code,fun _ => 0⟩
private def one (code : Bytes) (regs : List (Reg × Word) := []) := step (fun _ => true) (state code regs)

-- CALL pushes the next address below the old RSP and RET pops it.
#guard (one [0xe8,0x10,0,0,0]).map (fun s => (s.rip,s.regs 4,read s.mem 0x7ff8 8)) ==
  some (0x1015,0x7ff8,0x1005)
#guard ((one [0xe8,0xfb,0xff,0xff,0xff]).map (·.rip)) == some 0x1000
#guard (one [0xc3] [(4,0x1000)]).map (fun s => (s.rip,s.regs 4)) == some (0xc3,0x1008)
-- A 32-bit load clears the upper half, a 32-bit store writes four bytes.
#guard (one [0x8b,0x04,0x24] [(4,0x1000),(0,-1)]).map (·.regs 0) == some 0x24048b
#guard (one [0x89,0x04,0x24] [(0,-1),(4,0x8000)]).map (fun s => read s.mem 0x8000 8) == some 0xffffffff
-- RIP-relative addresses count from the next instruction. Narrow loads
-- extend, narrow stores leave the neighbours alone.
#guard (one [0x8b,0x05,0xfa,0xff,0xff,0xff]).map (·.regs 0) == some 0xfffa058b
#guard (one [0x0f,0xbe,0x00] [(0,0x1001)]).map (·.regs 0) == some 0xffffffbe
#guard (one [0x0f,0xb7,0x00] [(0,0x1000)]).map (·.regs 0) == some 0xb70f
#guard (one [0x66,0x89,0x08] [(0,0x1000),(1,-1)]).map (fun s => read s.mem 0x1000 4) == some 0x8ffff
-- REP MOVSL counts with all of RCX. Each element is read after the ones
-- before it were written, so overlapping copies repeat them.
#guard (one [0xf3,0xa5,1,2,3,4,5,6] [(1,2),(6,0x1000),(7,0x9000)]).map (fun s =>
  (s.rip,s.regs 1,s.regs 6,s.regs 7)) == some (0x1002,0,0x1008,0x9008)
#guard (one [0xf3,0xa5,1,2,3,4,5,6] [(1,2),(6,0x1000),(7,0x9000)]).map (fun s => read s.mem 0x9000 12) ==
  some 0x060504030201a5f3
#guard (one [0xf3,0xa5,1,2,3,4,5,6] [(1,2),(6,0x1000),(7,0x1004)]).map (fun s => read s.mem 0x1004 8) ==
  some 0x0201a5f30201a5f3
#guard (one [0xf3,0xa5] [(6,0x1000),(7,0x9000)]).map (fun s => read s.mem 0x9000 8) == some 0
#guard (one [0x66,0xa5,7] [(1,2),(6,0x1000),(7,0x9000)]).map (fun s =>
  (s.regs 1,s.regs 6,s.regs 7,read s.mem 0x9000 8)) == some (2,0x1002,0x9002,0xa566)
#guard (one [0xa4,7] [(6,0x1000),(7,0x9000)]).map (fun s => (s.regs 6,s.regs 7,read s.mem 0x9000 8)) ==
  some (0x1001,0x9001,0xa4)
-- Division traps on zero and on a quotient that does not fit.
#guard (one [0x48,0xf7,0xf1] [(0,7)]).isNone
#guard (one [0x48,0xf7,0xf1] [(0,7),(1,2)]).map (fun s => (s.regs 0,s.regs 2)) == some (3,1)
#guard (one [0x48,0xf7,0xf1] [(2,2),(1,2)]).isNone
#guard (one [0x48,0xf7,0xf9] [(0,BitVec.intMin 64),(2,-1),(1,-1)]).isNone
-- Flags after division are chosen by the environment, after CMP they are not.
#guard (one [0x48,0xf7,0xf1] [(0,7),(1,2)]).map (·.flags .ZF) == some true
#guard (one [0x39,0xc1] [(0,7),(1,2)]).map (·.flags .ZF) == some false

-- Floating point. 1 + 2 = 3, the comparison with a NaN sets ZF, PF and CF,
-- and a conversion out of range gives the smallest integer.
private def fp (code : Bytes) (a b : Word) :=
  step (fun _ => true) { state code with xmm := fun r => if r = 0 then a else if r = 1 then b else 0 }
private def nan : Word := 0x7ff8000000000000
#guard (fp [0xf2,0x0f,0x58,0xc1] 0x3ff0000000000000 0x4000000000000000).map (·.xmm 0) == some 0x4008000000000000
#guard (fp [0x66,0x0f,0x2f,0xc1] nan 0).map (fun s => (s.flags .ZF,s.flags .PF,s.flags .CF)) == some (true,true,true)
#guard (fp [0x66,0x0f,0x2f,0xc1] 0 0x4000000000000000).map (fun s => (s.flags .ZF,s.flags .PF,s.flags .CF)) ==
  some (false,false,true)
#guard (fp [0xf2,0x0f,0x2c,0xc1] 0 0xc008000000000000).map (·.regs 0) == some 0xfffffffd
#guard (fp [0xf2,0x0f,0x2c,0xc1] 0 nan).map (·.regs 0) == some 0x80000000
#guard (fp [0xf2,0x48,0x0f,0x2c,0xc1] 0 0x7fefffffffffffff).map (·.regs 0) == some 0x8000000000000000
-- The second operand of ADD is behind the instruction.
#guard (one [0x48,0x03,0x05,0,0,0,0,5,0,0,0,0,0,0,1] [(0,2)]).map (·.regs 0) == some 0x100000000000007

/-! ## Certificates

Each function is given by its Asm code, the bytes of every instruction and
the number of argument bytes, with certificates proposed by the inference. -/

private def f : Ident := .xH
private def make (code : List (Asm.Instruction × Bytes)) (args : Nat := 0) (given : List Reg := [])
    (pool : List (Nat × Bytes) := []) : Fn :=
  let bytes := code.flatMap Prod.snd
  let pcs := (code.foldl (fun (st : Nat × List Nat) x => (st.1 + x.2.length, st.1 :: st.2)) (0,[])).2.reverse
  let asm := code.map Prod.fst
  ⟨f,.xH,0x1000,bytes,args,given,{},makeLines bytes asm pcs (infer [{ id := f, given, brief := [], result := {} }] (fun _ => false) given [] asm),false,[],pool,[],[]⟩
/-- One variable of 16 bytes. -/
private def v : Var := ⟨.xO .xH,.xO .xH,0x2000,[.Init_space 16],plain (List.replicate 16 0),false⟩
private def accepted (code : List (Asm.Instruction × Bytes)) (args : Nat := 0) (given : List Reg := []) : Bool :=
  let g := make code args given
  closed [g] && g.sound [g] [v]
private def with_ (pool : List (Nat × Bytes)) (code : List (Asm.Instruction × Bytes)) : Bool :=
  let g := make code 0 [] pool
  closed [g] && g.sound [g] [v]
/-- Accepted under conditions on the run, and not without. -/
private def conditional (code : List (Asm.Instruction × Bytes)) : Bool :=
  let g := make code
  !closed [g] && g.sound [g] [v]

private def sp (o : Int) : Addrmode := .Addrmode (some .RSP) none (.inl o)
private def ax (o : Int) : Addrmode := .Addrmode (some .RAX) none (.inl o)
private def enter : Asm.Instruction × Bytes := (.Psubq_ri .RSP 8,[0x48,0x83,0xec,8])
private def leave : Asm.Instruction × Bytes := (.Paddq_ri .RSP 8,[0x48,0x83,0xc4,8])
private def ret : Asm.Instruction × Bytes := (.Pret,[0xc3])
private def save : Asm.Instruction × Bytes := (.Pmov_mr_a (sp 0) .RBX,[0x48,0x89,0x1c,0x24])
private def restore : Asm.Instruction × Bytes := (.Pmov_rm_a .RBX (sp 0),[0x48,0x8b,0x1c,0x24])
private def clobber : Asm.Instruction × Bytes := (.Pmovl_ri .RBX 1,[0xbb,1,0,0,0])
private def again : Asm.Instruction × Bytes :=
  (.Pcall_s f signature_main,[0xe8,0xf7,0xff,0xff,0xff])

#guard accepted [ret]
#guard accepted [enter,leave,ret]
#guard accepted [enter,save,clobber,restore,leave,ret]
#guard !accepted [enter,ret]                                   -- frame not released
#guard !accepted [enter,(.Paddq_ri .RSP 16,[0x48,0x83,0xc4,16]),ret]
#guard !accepted [clobber,ret]                                 -- RBX lost
#guard !accepted [enter,save,clobber,leave,ret]                -- RBX not restored
#guard !accepted [enter,clobber,save,restore,leave,ret]        -- saved too late
#guard !accepted [enter,save,clobber,leave,restore,ret]        -- read after release
#guard !accepted [enter,save,(.Pmovl_mr (sp 4) .RCX,[0x89,0x4c,0x24,4]),clobber,restore,leave,ret]
#guard !accepted [enter,(.Pmovl_mr (sp 0) .RBX,[0x89,0x1c,0x24]),clobber,
  (.Pmovl_rm .RBX (sp 0),[0x8b,0x1c,0x24]),leave,ret]          -- lower half only
#guard !accepted [(.Pmov_mr_a (sp 0) .RCX,[0x48,0x89,0x0c,0x24]),ret]    -- return address
#guard !accepted [enter,(.Pmov_mr_a (sp 8) .RCX,[0x48,0x89,0x4c,0x24,8]),leave,ret]
#guard !accepted [enter,(.Pmov_mr_a (sp 1) .RCX,[0x48,0x89,0x4c,0x24,1]),leave,ret]
#guard !accepted [(.Pmov_rr .RSP .RCX,[0x48,0x89,0xcc]),ret]            -- RSP written
#guard !accepted [enter,leave]                                 -- falls off the end
-- Recursion is accepted without a bound: nothing is claimed about
-- termination, and the bytes of the call have to reach the callee.
#guard accepted [enter,again,leave,ret]
#guard !accepted [enter,(again.1,[0xe8,0xf8,0xff,0xff,0xff]),leave,ret]  -- callee+1
#guard !accepted [again,ret]                                   -- displacement of another site
#guard !accepted [enter,(.Pjmp_s f signature_main,[0xeb,0xfa])]     -- tail call in a frame
#guard accepted [(.Pjmp_s f signature_main,[0xeb,0xfe])]
-- Stack arguments are read through the back link only, inside the
-- argument area which the certificate of each caller has to provide.
private def link : Asm.Instruction × Bytes := (.Pleaq .RAX (sp 16),[0x48,0x8d,0x44,0x24,16])
private def arg : Asm.Instruction × Bytes := (.Pmovl_rm .RCX (ax 0),[0x8b,8])
#guard accepted [enter,link,arg,leave,ret] 4
#guard !accepted [enter,link,arg,leave,ret] 3
#guard !accepted [enter,arg,leave,ret] 4                       -- RAX is not the link
#guard !accepted [enter,(.Pleaq .RAX (sp 8),[0x48,0x8d,0x44,0x24,8]),arg,leave,ret] 4
#guard !accepted [enter,again,link,arg,leave,ret] 16           -- own frame too small as caller
-- Comparisons of registers that may hold addresses have no counterpart.
private def compared : Asm.Instruction × Bytes := (.Pcmpq_rr .RCX .RDX,[0x48,0x39,0xd1])
private def zero (r : Ireg) (b : Nat) : Asm.Instruction × Bytes := (.Pxorl_r r,[0x31,b])
#guard !accepted [compared,ret]
#guard accepted [zero .RCX 0xc9,zero .RDX 0xd2,compared,ret]
-- The decoded operation decides, not the claimed instruction.
#guard !accepted [enter,save,clobber,(restore.1,[0x48,0x8b,0x0c,0x24]),leave,ret]
#guard !accepted [(.Pxorl_r .RAX,[0x31,0xc9]),ret]

/-! ## Variables -/

private def rel (o : Nat) : Addrmode := .Addrmode none none (.inr (v.id,BitVec.ofNat 64 o))
-- Function at 0x1000, variable at 0x2000.
#guard accepted [(.Pmovl_rm .RAX (rel 0),[0x8b,0x05,0xfa,0x0f,0,0]),ret]
#guard accepted [(.Pmovl_rm .RAX (rel 4),[0x8b,0x05,0xfe,0x0f,0,0]),ret]
#guard !accepted [(.Pmovl_rm .RAX (rel 0),[0x8b,0x05,0xfb,0x0f,0,0]),ret]        -- one byte off
#guard !accepted [(.Pmovq_rm .RAX (rel 0),[0x8b,0x05,0xfa,0x0f,0,0]),ret]        -- wrong width
#guard !accepted [(.Pmovl_rm .RAX (.Addrmode none none (.inr (f,0))),[0x8b,0x05,0xfa,0xff,0xff,0xff]),ret] -- code
#guard accepted [(.Pmovzb_rm .RAX (rel 3),[0x0f,0xb6,0x05,0xfc,0x0f,0,0]),ret]
#guard !accepted [(.Pmovsb_rm .RAX (rel 3),[0x0f,0xb6,0x05,0xfc,0x0f,0,0]),ret]  -- other extension
#guard accepted [(.Pmovl_mr (rel 0) .RCX,[0x89,0x0d,0xfa,0x0f,0,0]),ret]
-- Through registers, only after the address of the variable is taken.
private def address : Asm.Instruction × Bytes := (.Pleaq .RCX (rel 0),[0x48,0x8d,0x0d,0xf9,0x0f,0,0])
private def through (o : Int) : Addrmode := .Addrmode (some .RCX) none (.inl o)
private def put : Asm.Instruction × Bytes := (.Pmovl_mr (through 4) .RDX,[0x89,0x51,4])
#guard accepted [address,put,ret]
#guard !accepted [put,ret]
#guard accepted [put,ret] 0 [1]                                -- if all callers promise it
#guard !accepted [enter,again,leave,put,ret] 0 [1]             -- not after a call
-- The data of the frame through its address: inside of the data, not past
-- its end, not below it, and not once the register was changed.
private def past : Asm.Instruction × Bytes := (.Pmovl_mr (through 8) .RDX,[0x89,0x51,8])
#guard accepted [enter,(.Pmovl_ri .RCX 0,[0xb9,0,0,0,0]),(.Pleaq .RCX (sp 0),[0x48,0x8d,0x0c,0x24]),put,leave,ret]
#guard !accepted [enter,(.Pmovl_ri .RCX 0,[0xb9,0,0,0,0]),(.Pleaq .RCX (sp 0),[0x48,0x8d,0x0c,0x24]),past,leave,ret]
#guard !accepted [enter,(.Pleaq .RCX (sp 0),[0x48,0x8d,0x0c,0x24]),(.Pmovq_mr (through 4) .RDX,[0x48,0x89,0x51,4]),
  leave,ret]
#guard !accepted [enter,(.Pleaq .RCX (sp 0),[0x48,0x8d,0x0c,0x24]),(.Pmovl_mr (through (-4)) .RDX,[0x89,0x51,0xfc]),
  leave,ret]
#guard !accepted [enter,(.Pleaq .RCX (sp 0),[0x48,0x8d,0x0c,0x24]),(.Paddq_ri .RCX 4,[0x48,0x83,0xc1,4]),put,leave,ret]
#guard !accepted [enter,(.Pleaq .RCX (sp 0),[0x48,0x8d,0x0c,0x24]),leave,put,ret]   -- frame given back
#guard accepted [address,(.Paddq_ri .RCX 4,[0x48,0x83,0xc1,4]),put,ret]
-- An index is an integer, but an unknown one might be a stack address.
private def index (r : Ireg) (b : Nat) : Asm.Instruction × Bytes :=
  (.Pmovl_rm .RAX (.Addrmode (some .RCX) (some (r,4)) (.inl 0)),[0x8b,0x04,b])
#guard accepted [address,(.Pmovsl_rr .RDX .RDX,[0x48,0x63,0xd2]),index .RDX 0x91,ret]
#guard !accepted [address,index .RDX 0x91,ret]
-- Stack addresses never reach a variable, so a pointer read back is clean.
private def keep : Asm.Instruction × Bytes := (.Pmovq_mr (through 8) .RDX,[0x48,0x89,0x51,8])
#guard !accepted [address,keep,ret]
#guard accepted [address,zero .RDX 0xd2,keep,ret]
#guard accepted [address,(.Pmovq_rm .RCX (through 8),[0x48,0x8b,0x49,8]),put,ret]
-- Spilled and reloaded, unless the slot was overwritten.
private def spill : Asm.Instruction × Bytes := (.Pmovq_mr (sp 0) .RCX,[0x48,0x89,0x0c,0x24])
private def reload : Asm.Instruction × Bytes := (.Pmovq_rm .RCX (sp 0),[0x48,0x8b,0x0c,0x24])
#guard accepted [enter,(address.1,[0x48,0x8d,0x0d,0xf5,0x0f,0,0]),spill,reload,put,leave,ret]
#guard !accepted [enter,(address.1,[0x48,0x8d,0x0d,0xf5,0x0f,0,0]),spill,
  (.Pmovq_mr (sp 0) .RDX,[0x48,0x89,0x14,0x24]),reload,put,leave,ret]

/-! ## Constants in memory -/

private def one' : LCC.Float := Float.of_bits 0x3ff0000000000000
private def bytes1 : Bytes := [0,0,0,0,0,0,0xf0,0x3f]
private def fconst : Asm.Instruction × Bytes := (.Pmovsd_fi .XMM0 one',[0xf2,0x0f,0x10,0x05,0xf8,0x0f,0,0])
#guard with_ [(0x2000,bytes1)] [fconst,ret]
#guard !with_ [(0x2000,bytes1.set 0 1)] [fconst,ret]              -- another number
#guard !with_ [(0x2001,bytes1)] [fconst,ret]                      -- another place
#guard !with_ [] [fconst,ret]
#guard !with_ [(0x2000,bytes1)] [(.Pmovss_fi .XMM0 (Float32'.of_bits 0),fconst.2),ret]
private def big : Asm.Instruction × Bytes := (.Pandq_ri .RAX 0x3ff0000000000000,[0x48,0x23,0x05,0xf9,0x0f,0,0])
#guard with_ [(0x2000,bytes1)] [big,ret]
#guard !with_ [(0x2000,bytes1.set 6 0xe0)] [big,ret]
#guard !with_ [(0x2000,bytes1)] [(big.1,big.2.set 1 0x0b),ret]    -- OR
-- The sign is changed by a mask of 16 bytes, of which 8 matter.
private def negate : Asm.Instruction × Bytes := (.Pnegd .XMM0,[0x66,0x0f,0x57,0x05,0xf8,0x0f,0,0])
private def mask : Bytes := [0,0,0,0,0,0,0,0x80,0,0,0,0,0,0,0,0]
#guard with_ [(0x2000,mask)] [negate,ret]
#guard !with_ [(0x2000,mask.set 7 0x81)] [negate,ret]
#guard !with_ [(0x2000,mask.take 7)] [negate,ret]
#guard accepted [enter,(.Pmovsd_mf (sp 0) .XMM1,[0xf2,0x0f,0x11,0x0c,0x24]),leave,ret]
#guard !accepted [enter,(.Pmovsd_mf (sp 8) .XMM1,[0xf2,0x0f,0x11,0x4c,0x24,8]),leave,ret]  -- return address

/-! ## Jump tables

An index in RDI, set by one instruction, a jump through a table of two
distances at 0x2000, and what follows the jump. The goals are given by
their distance from the end of the jump. -/

#guard dec [0x48,0x63,0x14,0xb8] == some ⟨4,.widen 2 ⟨some 0,some (7,4),0⟩⟩
#guard (one [0x48,0x63,0x14,0xb8] [(0,0xffc),(7,1)]).map (·.regs 2) == some 0xffffffffb8146348
private def jumped (index : Asm.Instruction × Bytes) (goals : Int × Int) (after : List (Asm.Instruction × Bytes))
    (address : Bytes := [0x14,0xb8]) (size : Nat := 8) : Bool :=
  let n := index.2.length
  let entry (g : Int) := digits 4 (BitVec.ofInt 32 (0x1000 + n + 16 + g - 0x2000)).toNat
  let g := make ([index,(.Pjmptbl .RDI [.xH,.xO .xH],
    [0x48,0x8d,0x05] ++ digits 4 (0x1000 - n - 7) ++ [0x48,0x63] ++ address ++ [0x48,0x01,0xd0,0xff,0xe0])] ++ after)
    0 [] [(0x2000,(entry goals.1 ++ entry goals.2).take size)]
  let g := { g with lines := g.lines.map fun l => match l.instr with
    | .Pjmptbl .. => { l with emits := [l.pc,l.pc+7,l.pc+11,l.pc+14] }
    | _ => l }
  closed [g] && g.sound [g] [v]
private def one₁ : Asm.Instruction × Bytes := (.Pmovl_ri .RDI 1,[0xbf,1,0,0,0])
private def rets : List (Asm.Instruction × Bytes) := [(.Plabel .xH,[]),ret,(.Plabel (.xO .xH),[]),ret]
#guard jumped one₁ (0,1) rets
#guard !jumped one₁ (0,0) rets                     -- the other label
#guard !jumped one₁ (0x7000000,1) rets
#guard !jumped one₁ (0,1) rets [0x14,0xb8] 7       -- too short
#guard !jumped one₁ (0,1) rets [0x14,0xb0]         -- another index
#guard !jumped one₁ (0,1) rets [0x14,0x78]         -- another scale
-- The jump uses all 64 bits of the index, and only 32 are known in Asm.
#guard !jumped (.Pmov_rr .RDI .RSI,[0x48,0x89,0xf7]) (0,1) rets
#guard !jumped (.Pmovls_rr .RDI,[]) (0,1) rets
#guard jumped (.Pmovzl_rr .RDI .RSI,[0x89,0xf7]) (0,1) rets
#guard jumped (.Paddl_ri .RDI 1,[0x83,0xc7,1]) (0,1) rets
-- The addition changes the flags, which Asm keeps.
private def then_ (i : Asm.Instruction) (b : Nat) : List (Asm.Instruction × Bytes) :=
  [(.Plabel .xH,[]),(i,[b,0]),(.Plabel (.xO .xH),[]),ret]
#guard jumped one₁ (0,2) (then_ (.Pjmp_l (.xO .xH)) 0xeb)
#guard !jumped one₁ (0,2) (then_ (.Pjcc .Cond_e (.xO .xH)) 0x74)

/-! ## Merged constants

"bc" and the end of "abc", at common addresses. -/

private def text (n : Nat) (a : Nat) (bs : Bytes) (shared : Bool := true) : Var :=
  ⟨.ofNat n,.ofNat n,a,bs.map fun b => .Init_int8 (BitVec.ofNat 32 b),plain bs,shared⟩
private def abc := text 1 0x2000 [97,98,99,0]
private def bc := text 2 0x2001 [98,99,0]
#guard abc.meets bc && bc.meets abc
#guard !abc.meets (text 2 0x2002 [98,99,0])
#guard !abc.meets (text 2 0x2001 [98,100,0])
#guard parted [abc,bc] (.Vptr abc.block 0) (.Vptr abc.block 1)
#guard !parted [abc,bc] (.Vptr abc.block 1) (.Vptr bc.block 0)
#guard parted [abc,bc,text 3 0x3000 [0] false] (.Vptr abc.block 1) (.Vptr (.ofNat 3) 0)

/-! ## Conditions on the run -/
private def local_ : Asm.Instruction × Bytes := (.Pleaq .RCX (sp 0),[0x48,0x8d,0x0c,0x24])
-- Through a pointer to a local variable past the end of the data, and
-- through an unknown one. Inside of the data no condition is needed.
#guard accepted [enter,local_,put,leave,ret]
#guard conditional [enter,local_,past,leave,ret]
#guard conditional [put,ret]
#guard conditional [compared,ret]
#guard conditional [address,keep,ret]
-- Never where a certificate keeps the register of a caller.
#guard !conditional [enter,save,clobber,local_,put,restore,leave,ret]
private def wide (n : Nat) (i : Asm.Instruction) : Asm.Instruction × Bytes := (i,[0x48,0x83,n,16])
#guard accepted [wide 0xec (.Psubq_ri .RSP 16),save,clobber,(.Pleaq .RCX (sp 8),[0x48,0x8d,0x4c,0x24,8]),put,
  restore,wide 0xc4 (.Paddq_ri .RSP 16),ret]
#guard conditional [wide 0xec (.Psubq_ri .RSP 16),save,clobber,(.Pleaq .RCX (sp 8),[0x48,0x8d,0x4c,0x24,8]),past,
  restore,wide 0xc4 (.Paddq_ri .RSP 16),ret]
-- A changed instruction is refused in spite of the condition.
#guard !conditional [enter,local_,(past.1,[0x89,0x51,9]),leave,ret]
#guard !conditional [enter,local_,(past.1,[0x89,0x59,8]),leave,ret]
#guard !accepted [enter,local_,(put.1,[0x89,0x51,5]),leave,ret]
#guard !accepted [enter,local_,(put.1,[0x89,0x59,4]),leave,ret]

-- A string move counts with 64 bits, and only 32 are known in Asm. It loses
-- all three registers.
private def count : Asm.Instruction × Bytes := (.Pmovl_ri .RCX 17,[0xb9,17,0,0,0])
private def repeated : Asm.Instruction × Bytes := (.Prep_movsl,[0xf3,0xa5])
#guard conditional [count,repeated,ret]
#guard !conditional [repeated,ret]
#guard !conditional [count,(.Prep_movsl,[0xa4]),ret]
#guard !conditional [count,(.Pmovsw,[0xf3,0xa5]),ret]
#guard conditional [(.Pmovsw,[0x66,0xa5]),(.Pmovsb,[0xa4]),ret]
#guard !accepted [(.Pmovsb,[0xa4]),ret]
#guard (make [address,put,(.Pmovsb,[0xa4]),put,ret]).lines.map (·.guard) == [false,false,true,true,false]

-- Copies of bytes which need not be a value, by a load and a store. The marks
-- are the numbers of the loads.
private def copying (marks : List Nat) (code : List (Asm.Instruction × Bytes)) : Fn :=
  let marks k := decide (k ∈ marks)
  let g := make code
  let asm := code.map Prod.fst
  { g with lines := decodeLines g false marks 0 0 asm (infer [{ id := f, given := [], brief := [], result := {} }] marks [] [] asm) }
private def copies (marks : List Nat) (code : List (Asm.Instruction × Bytes)) : Bool :=
  let g := copying marks code
  closed [g] true && !closed [g] && g.sound [g] [v]
private def copiesIf (marks : List Nat) (code : List (Asm.Instruction × Bytes)) : Bool :=
  let g := copying marks code
  !closed [g] true && g.sound [g] [v]
private def dx (o : Int) : Addrmode := .Addrmode (some .RDX) none (.inl o)
private def goal : Asm.Instruction × Bytes := (.Pleaq .RDX (rel 0),[0x48,0x8d,0x15,0xf9,0x0f,0,0])
private def goal' : Asm.Instruction × Bytes := (goal.1,[0x48,0x8d,0x15,0xf5,0x0f,0,0])
private def frame : Asm.Instruction × Bytes := (.Psubq_ri .RSP 24,[0x48,0x83,0xec,24])
private def unframe : Asm.Instruction × Bytes := (.Paddq_ri .RSP 24,[0x48,0x83,0xc4,24])
private def load8 : Asm.Instruction × Bytes := (.Pmovq_rm .RCX (dx 0),[0x48,0x8b,0x0a])
private def store8 : Asm.Instruction × Bytes := (.Pmovq_mr (dx 8) .RCX,[0x48,0x89,0x4a,8])
private def load2 : Asm.Instruction × Bytes := (.Pmovw_rm .RCX (dx 0),[0x66,0x8b,0x0a])
private def store2 : Asm.Instruction × Bytes := (.Pmovw_mr (dx 8) .RCX,[0x66,0x89,0x4a,8])
private def load1 : Asm.Instruction × Bytes := (.Pmovb_rm .RCX (dx 0),[0x8a,0x0a])
private def store1 : Asm.Instruction × Bytes := (.Pmovb_mr (dx 8) .RCX,[0x88,0x4a,8])
private def slot8 (o : Nat) : Asm.Instruction × Bytes := (.Pmovq_mr (sp o) .RCX,[0x48,0x89,0x4c,0x24,o])
private def from8 (o : Nat) : Asm.Instruction × Bytes := (.Pmovq_rm .RCX (sp o),[0x48,0x8b,0x4c,0x24,o])
-- In a variable, from it to the frame, and in the frame.
#guard copies [1] [goal,load8,store8,ret]
#guard copies [1,3,5] [goal,load8,store8,load2,store2,load1,store1,ret]
#guard copies [2] [frame,goal',load8,slot8 8,unframe,ret]
#guard copies [1] [frame,from8 0,slot8 8,unframe,ret]
-- Without the mark a load of 1 or 2 bytes has no value.
#guard copies [1] [goal,load1,store1,ret] && !accepted [goal,load1,store1,ret]
-- The frame may hold addresses in the stack, so a variable gets its bytes
-- under a condition only. The same holds for unknown addresses.
#guard copiesIf [2] [frame,goal',from8 0,store8,unframe,ret]
#guard copiesIf [0] [load8,store8,ret]
-- What was copied from a variable can be stored in one after a reload.
#guard copies [2] [frame,goal',load8,slot8 8,from8 8,store8,unframe,ret]
#guard !copies [2] [frame,goal',load8,slot8 8,load2,store2,unframe,ret]
-- Not over the slot of a saved register, the return address or another frame.
#guard (copying [2] [frame,save,from8 8,slot8 0,restore,unframe,ret]).lines.map (·.guard) ==
  [false,false,true,false,false,false,false]
#guard !copies [2] [frame,save,from8 8,slot8 0,restore,unframe,ret]
#guard !copies [1] [frame,from8 0,slot8 24,unframe,ret]
#guard !copies [1] [frame,from8 24,slot8 0,unframe,ret]
-- Other bytes, another register, and an address which the load changes.
#guard !copies [1] [goal,(load8.1,[0x48,0x8b,0x4a]),store8,ret]
#guard !copies [1] [goal,(load2.1,[0x0f,0xb7,0x0a]),store2,ret]
#guard !copies [1] [goal,load8,(store8.1,[0x48,0x89,0x42,8]),ret]
#guard !copies [1] [goal,load8,store2,ret]
#guard !copies [1] [goal,(.Pmovq_rm .RDX (dx 0),[0x48,0x8b,0x12]),(.Pmovq_mr (dx 8) .RDX,[0x48,0x89,0x52,8]),ret]
-- A mark elsewhere is refused.
#guard !copies [2] [goal,load8,store8,ret] && !copies [0,1] [goal,load8,store8,ret]

/-! The condition itself, for the state before the store in the function
above: RSP at offset 96 with data in [104,112), called from a frame of 16
bytes at offset 120 with data in [128,136). -/

private def inner : Abs := { Abs.entry [] with frame := 16, area := (8,16) }
private def caller' : Fn := ⟨f,.xH,0x1000,[],0,[],{},[⟨.Pret,some inner,0,[0],false,false⟩],false,[],[],[],[]⟩
private def stackMemory : Option LCC.Mem := do
  let (m,b) := Mem.alloc Mem.empty 0 200
  Mem.storev .Mint64 m (.Vptr b (BitVec.ofNat 64 112)) (.Vptr caller'.block 0)
private def inside (x : Int) (n : Nat) : Option Bool := stackMemory.map fun m =>
  walk [caller'] m .xH x n 10 inner 96
#guard inside 104 8 == some true
#guard inside 108 4 == some true
#guard inside 103 1 == some false                              -- a tracked slot
#guard inside 108 8 == some false                              -- the return slot
#guard inside 128 8 == some true                               -- data of the caller
#guard inside 120 8 == some false                              -- a slot of the caller
#guard inside 136 1 == some false                              -- beyond all frames
