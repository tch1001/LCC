/-
  LCC — Lean C Compiler
  Execute the IA32 subset of the shared x86 Asm instruction syntax.
  Decode register operands and byte displacements, check them against
  the restricted addressing modes, then use the IA32 word semantics.
-/
import LCC.X86_32.LowerProof

namespace LCC.X86_32

/-- Propose a word offset. The exact-address check below rejects negative,
    unaligned, indexed, symbolic or non-ESP addresses. -/
private def disp : Asm.Addrmode → Nat
  | .Addrmode _ _ (.inl n) => n.toNat / 4
  | _ => 0

private theorem disp_addr (n : Nat) : disp (addr n) = n := by
  simp [disp, addr]
  <;> omega

/-- Extract the variable operands. The final equality check in
    `decodeInsn` also validates every fixed operand and immediate. -/
private def candidate : Asm.Instruction → Option Insn
  | .Pmovl_ri .RAX x => some (.constA x)
  | .Pmovl_ri .RDX x => some (.constD x)
  | .Pmovl_rm .RAX a => some (.loadA (disp a))
  | .Pmovl_rm .RDX a => some (.loadD (disp a))
  | .Pmovl_rm .RCX a => some (if a = addr 0 then .loadC else .loadHighC)
  | .Pmovss_fm .XMM0 a => some (.loadS (disp a))
  | .Pmovsd_fm .XMM0 a => some (.loadF (disp a))
  | .Pmovss_fm .XMM1 _ => some .reloadS
  | .Pmovsd_fm .XMM1 _ => some .reloadF
  | .Pmovl_mr _ .RAX => some .storeA
  | .Pmovl_mr _ .RDX => some .storeD
  | .Pmovss_mf _ .XMM0 => some .storeS
  | .Pmovsd_mf _ .XMM0 => some .storeF
  | .Pflds_m _ => some .flds
  | .Pfldl_m _ => some .fldl
  | .Psubl_ri .RSP _ => some .sub8
  | .Paddl_ri .RSP _ => some .add8
  | .Padcl_rr .RDX .RCX => some .adcD
  | .Psbbl_rr .RDX .RCX => some .sbbD
  | .Pandl_rr .RDX .RCX => some .andD
  | .Porl_rr .RDX .RCX => some .orD
  | .Pxorl_rr .RDX .RCX => some .xorD
  | .Pcmpl_rr .RAX .RCX => some .cmpl
  | .Psetcc c .RAX => some (.setcc c)
  | .Psetcc c .RCX => some (.setccC c)
  | .Pcomiss_ff .XMM0 .XMM1 => some .comiss
  | .Pcomisd_ff .XMM0 .XMM1 => some .comisd
  | .Pcomiss_ff .XMM1 .XMM0 => some .comissRev
  | .Pcomisd_ff .XMM1 .XMM0 => some .comisdRev
  | .Pimull_rr .RDX .RCX => some .imulD
  | .Pimull_rr .RCX .RAX => some .imulC
  | .Paddl_rr .RDX .RCX => some .addD
  | .Pmull_r .RCX => some .mulAC
  | .Pnegl .RAX => some .negA
  | .Padcl_ri .RDX _ => some .adcZeroD
  | .Pnegl .RDX => some .negD
  | .Pnotl .RAX => some .notA
  | .Pnotl .RDX => some .notD
  | .Pcltd => some .cltd
  | .Pmovzb_rr .RAX .RAX => some .movzbl
  | .Pmovsb_rr .RAX .RAX => some .movsbl
  | .Pmovzw_rr .RAX .RAX => some .movzwl
  | .Pmovsw_rr .RAX .RAX => some .movswl
  | .Pcvtsd2ss_ff .XMM0 .XMM0 => some .cvtsd2ss
  | .Pcvtss2sd_ff .XMM0 .XMM0 => some .cvtss2sd
  | .Pcvtsi2sd_fr .XMM0 .RAX => some .cvtsi2sd
  | .Pcvtsi2ss_fr .XMM0 .RAX => some .cvtsi2ss
  | .Paddl_rr .RAX .RCX => some (.arith .addl)
  | .Psubl_rr .RAX .RCX => some (.arith .subl)
  | .Pimull_rr .RAX .RCX => some (.arith .imull)
  | .Pandl_rr .RAX .RCX => some (.arith .andl)
  | .Porl_rr .RAX .RCX => some (.arith .orl)
  | .Pxorl_rr .RAX .RCX => some (.arith .xorl)
  | .Padds_ff .XMM0 .XMM1 => some (.arith .addss)
  | .Psubs_ff .XMM0 .XMM1 => some (.arith .subss)
  | .Pmuls_ff .XMM0 .XMM1 => some (.arith .mulss)
  | .Pdivs_ff .XMM0 .XMM1 => some (.arith .divss)
  | .Paddd_ff .XMM0 .XMM1 => some (.arith .addsd)
  | .Psubd_ff .XMM0 .XMM1 => some (.arith .subsd)
  | .Pmuld_ff .XMM0 .XMM1 => some (.arith .mulsd)
  | .Pdivd_ff .XMM0 .XMM1 => some (.arith .divsd)
  | _ => none

private theorem candidate_asm (i : Insn) : candidate i.asm = some i := by
  cases i with
  | arith op => cases op <;> rfl
  | loadA n => exact congrArg (fun x => some (Insn.loadA x)) (disp_addr n)
  | loadD n => exact congrArg (fun x => some (Insn.loadD x)) (disp_addr n)
  | loadF n => exact congrArg (fun x => some (Insn.loadF x)) (disp_addr n)
  | loadS n => exact congrArg (fun x => some (Insn.loadS x)) (disp_addr n)
  | _ => rfl

def decodeInsn (a : Asm.Instruction) : Option Insn := do
  let i ← candidate a
  guard (i.encodable = true ∧ i.asm = a)
  return i

theorem decodeInsn_iff (a : Asm.Instruction) (i : Insn) :
    decodeInsn a = some i ↔ i.encodable = true ∧ i.asm = a := by
  constructor
  · intro h
    unfold decodeInsn guard at h
    obtain ⟨j, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    obtain rfl := Option.some.inj h
    assumption
  · rintro ⟨he, rfl⟩
    simp [decodeInsn, candidate_asm, he, guard]

private def pop (s : State) : Option (Int32 × State) :=
  match s.stack with
  | some ra :: tail => some (ra, { s with stack := tail })
  | _ => none

/-- A return is required and must end the instruction stream. Unknown
    opcodes, malformed addresses and stuck instructions reject the run. -/
def runCode : Asm.code → State → Option (Int32 × State)
  | [], _ => none
  | a :: rest, s =>
    if a = .Pret then if rest.isEmpty then pop s else none
    else do
      let i ← decodeInsn a
      let s' ← step s i
      runCode rest s'

private theorem runCode_map (c : Code) (s : State) (h : c.all Insn.encodable = true) :
    runCode (c.map Insn.asm ++ [.Pret]) s = (exec c s).bind pop := by
  induction c generalizing s with
  | nil => rw [List.map_nil, List.nil_append, runCode, if_pos rfl]; rfl
  | cons i c ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hn : i.asm ≠ .Pret := by
      intro he
      have hc := candidate_asm i
      rw [he] at hc
      contradiction
    have hd := (decodeInsn_iff i.asm i).mpr ⟨h.1, rfl⟩
    rw [List.map_cons, List.cons_append, runCode, if_neg hn, hd, exec]
    cases hs : step s i <;> simp [hs, fun t => ih t h.2]

theorem runCode_asm {g : Function} (h : g.body.all Insn.encodable = true) (s : State) :
    runCode g.asm.fn_code s = g.run s := runCode_map g.body s h

def compileAsm (f : Cminor.Function) : Option Asm.Function := (compile f).map Function.asm

/-- Relate the concrete Asm program fragment to the real Cminor call and
    return steps via the IA32 semantics. No assumption about pointer size
    in the existing x86-64 `Asm.exec_instr` is used. -/
theorem compileAsm_correct [ExternalCalls] {f : Cminor.Function} {g : Asm.Function}
    (h : compileAsm f = some g) (ge : Cminor.genv) (m : Mem) (k : Cminor.Cont)
    (args : List Scalar) (ha : args.map Scalar.typ = proj_sig_args f.fn_sig)
    (s : State) (ra : Int32) (tail : Stack) (hs : s.stack = initStack args ra tail) :
    ∃ (v : Scalar) (mid : Cminor.State) (m' : Mem) (s' : State),
      Cminor.Step ge (.Callstate (.Internal f) (args.map Scalar.val) k m) E0 mid ∧
      Cminor.Step ge mid E0 (.Returnstate v.val (Cminor.call_cont k) m') ∧
      v.typ = proj_sig_res f.fn_sig ∧ runCode g.fn_code s = some (ra, s') ∧
      s'.stack = (pack args).map some ++ tail ∧ returned s' v := by
  obtain ⟨g, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_, _, _, _, he, _⟩ := compile_spec hc
  rw [runCode_asm he]
  exact compile_correct hc ge m k args ha s ra tail hs

end LCC.X86_32
