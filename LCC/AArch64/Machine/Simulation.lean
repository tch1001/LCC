/- Simulation of expanded assembly by the machine. -/
import LCC.AArch64.Machine.Program

namespace LCC.AArch64.Machine
open Asm Smallstep

variable {A : Place} {fixed : Address → Prop} {img : Image} {lib : Library} {ge : Genv} {abi : Archi.AbiKind}
  {rs rs' : Regset} {m m' : Mem} {s s' : MState} {f : Function} {b : Block} {o : Ptrofs} {base : Address} {i : Instruction}
  {l : List Inst}

variable [ExternalCalls]

theorem simulation (lib_ok : Faithful abi fixed img lib ge) {st st' : State} {t : Trace}
    (step : Expanded.Step abi img.relocation ge st t st') (h : Matches fixed img lib ge st s) :
    (∃ s', Plus Step lib s t s' ∧ Matches fixed img lib ge st' s') ∨
      (distance st' < distance st ∧ t = E0 ∧ Matches fixed img lib ge st' s) := by
  cases step with
  | internal b ofs f i rs m rs' m' hpc hfun hinstr haligned hexec =>
    rcases internal_simulation h hpc hfun hinstr haligned hexec with r | ⟨d, r⟩
    · exact .inl r
    · exact .inr ⟨d, rfl, r⟩
  | builtin b ofs f ef args res rs m vargs t vres rs' m' lbl body hpc hfun hinstr hkept hbody hcode haligned hargs hext hrs =>
    obtain ⟨A, base, st, here, stack⟩ := internal_step h hpc hfun hinstr
    obtain ⟨l, hl, size, -⟩ := here.lower
    cases ef <;> try contradiction
    cases res <;> try contradiction
    have hext : ExtcallDebugSem _ vargs m t vres m' := hext
    cases hext
    cases hbody
    rw [List.length_nil, Expanded.pass_zero] at hrs
    subst hrs
    have regs : Regs A (undef_regs ([.X16, .X30].map .IR) rs) s := st.regs.undef _
    have next : nextinstr (undef_regs ([.X16, .X30].map .IR) rs) .PC = Val.offset_ptr (rs .PC) POfs.one := by
      simp [nextinstr, undef_regs, Asm.set]
    refine .inr ⟨here.closer next, rfl, .intro ⟨regs.nextinstr, st.mem, st.layout⟩ here.world (here.step next ?_ ?_) ?_⟩
    · simp [Expand.byteSize]
    · intro _ h
      exact (by simpa [setsFlags] using h : Bit (rs (.CR .CC)) s.flags.c)
    · intro b o a h ha
      exact stack b o a (show rs .SP = _ from h) ha
  | external b ef args result rs m t rs' m' hpc hfun haligned hargs hext hrs =>
    cases h with
    | @intro A _ _ _ st world pc stack =>
      have here := pc.external b ef hpc hfun
      obtain ⟨a, ha, nz, entry⟩ := world.external b ef hfun
      cases here.symm.trans ha
      obtain ⟨A', s', sub, run, next, same, st'⟩ :=
        lib_ok.simulates st world (stack_aligned st stack haligned) hpc hfun ha hargs hext
      have world' := (world.mono sub).congr same
      refine .inl ⟨s', plus_one Step (.library nz entry run), .intro ⟨?_, st'.mem, st'.layout⟩ world' ?_ ?_⟩
      · rw [hrs]; exact st'.regs.setPC _
      · exact world'.enter ((st.regs.x .X30).mono sub) (by rw [hrs]; simp [Asm.set]) next
      · intro b' o' a' h' ha'
        rw [hrs] at h'
        have h' : rs .SP = .Vptr b' o' := by
          rw [← h', ← external_stack (ef_sig ef) result rs]; simp [Asm.set]
        obtain ⟨a, ha, -⟩ := (show Rep A (.Vptr b' o') s.sp from h' ▸ st.regs.sp)
        cases (sub _ _ ha).symm.trans ha'
        exact stack b' o' _ h' ha

/-- The machine runs the loaded program as the semantics of expanded assembly
    says. -/
theorem machine_forward {p : Asm.Program} {size : Int} {start : MState}
    (lib_ok : Faithful abi fixed img lib (LCC.Genv.globalenv p)) (loaded : Loaded fixed img lib size p start) :
    ForwardSimulation (Expanded.semantics abi img.relocation size p)
      (semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv p)) start) := by
  refine forward_simulation_star (fun _ => rfl) (Matches fixed img lib (LCC.Genv.globalenv p)) ?_ ?_ distance
    fun st t st' step s h => simulation lib_ok step h
  · intro st init
    cases init with
    | intro m₀ m stk hmem hstack =>
      obtain ⟨A, hstk, world, mem, layout⟩ := loaded.memory _ _ _ hmem hstack
      have main := (world.linked ⟨⟨[], .Xvoid, cc_default⟩, []⟩ 0).symbol p.prog_main 0 start.pc (by
        simp only [Image.env, Env.symbolAt, loaded.main, Option.map_some]
        exact congrArg some (BitVec.add_zero _))
      refine ⟨start, rfl, .intro ⟨⟨?_, ?_, ?_, ?_⟩, mem, layout⟩ world (world.enter main ?_ rfl) ?_⟩
      · intro r
        cases r <;> simp only [Asm.set, reduceCtorEq, Preg.IR.injEq, if_false, if_true] <;> try trivial
        exact loaded.link
      · intro r; simp only [Asm.set, reduceCtorEq, if_false]; trivial
      · simp only [Asm.set, if_true]
        refine ⟨_, hstk, ?_⟩
        rw [BitVec.sub_add_cancel]
      · constructor <;> simp only [Asm.set, reduceCtorEq, if_false] <;> exact .undef _
      · simp only [Asm.set, reduceCtorEq, if_false, if_true]
        unfold LCC.Genv.symbol_address
        split
        · exact (Expanded.enter_function _ _).symm
        · rfl
      · intro b o a h ha
        simp only [Asm.set, if_true] at h
        cases h
        cases hstk.symm.trans ha
        obtain ⟨h₁, h₂⟩ := loaded.aligned
        simp only [POfs.repr, I64.repr, BitVec.toNat_sub, BitVec.toNat_ofInt]
        omega
  · intro st s r h final
    cases h with
    | intro st world pc stack =>
      cases final with
      | final_state_intro _ _ _ hpc hresult =>
        have : (s.x 0).setWidth 32 = r := (show Rep _ (.Vint r) _ from hresult ▸ st.regs.x .X0)
        rw [← this]
        exact .intro s (pc.null hpc)

end LCC.AArch64.Machine
