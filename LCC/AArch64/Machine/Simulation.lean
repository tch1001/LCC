/- Simulation of expanded assembly by the machine. -/
import LCC.AArch64.Machine.CopyStep
import LCC.AArch64.Machine.ExtraStep

namespace LCC.AArch64.Machine
open Asm Smallstep

variable {A : Place} {zones : Zones} {img : Image} {lib : Library} {ge : Genv} {abi : Archi.AbiKind}
  {rs rs' : Regset} {m m' : Mem} {s s' : MState} {f : Function} {b : Block} {o : Ptrofs} {base : Address} {i : Instruction}
  {l : List Inst}

variable [ExternalCalls]

/-- Notes for a debugger have no code. The mark in front of a block copy or of
    a builtin without a meaning in CompCert has none either, and the code
    after it does what the mark says. -/
theorem builtin_simulation {size' : Int} {p : Asm.Program} (lib_ok : Faithful abi zones img lib size' p)
    (program : ge = LCC.Genv.globalenv p) {ef : ExternalFunction} {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg}
    {vargs : List Val} {t : Trace} {vres : Val} {lbl : Label} {body : Code}
    (h : Matches zones img lib ge (.State rs m) s) (hpc : rs .PC = .Vptr b o)
    (hfun : LCC.Genv.find_funct_ptr ge b = some (.Internal f))
    (hinstr : find_instr (POfs.unsigned o) f.fn_code = some (.Pbuiltin ef args res)) (hkept : Expanded.kept ef = true)
    (hbody : Expand.builtinBody lbl ef args res = .ok body) (hcode : body <+: f.fn_code.drop ((POfs.unsigned o).toNat + 1))
    (haligned : Expand.specified ef = true → Expanded.Aligned (rs .SP))
    (hargs : EvalBuiltinArgs (LCC.Genv.to_senv ge) rs (rs .SP) m args vargs)
    (hext : external_call ef (LCC.Genv.to_senv ge) vargs m t vres m')
    (hrs : rs' = Expanded.pass body.length (set_res res vres
      (undef_regs (.IR .X16 :: .IR .X30 :: (destroyed_by_builtin ef).map preg_of) rs))) :
    (∃ s', Plus (Step zones) lib s t s' ∧ Matches zones img lib ge (.State rs' m') s') ∨
      (distance (.State rs' m') < distance (.State rs m) ∧ t = E0 ∧ Matches zones img lib ge (.State rs' m') s) := by
  obtain ⟨A, base, st, here, stack⟩ := internal_step h hpc hfun hinstr
  obtain ⟨l, hl, size, -⟩ := here.lower
  obtain ⟨len, -⟩ := checkCode_some here.placed.check
  cases ef <;> try contradiction
  case EF_debug =>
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
  case EF_builtin name sg =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (show (ExtraBuiltin.lookup name sg).isSome = true from hkept)
    have hbody : Expand.extraBody x args res = .ok body := by
      simpa only [Expand.builtinBody, hx] using hbody
    have hext : builtin_or_external_sem name sg _ vargs m t vres m' := hext
    rw [builtin_or_external_sem, ExtraBuiltin.unknown hx] at hext
    obtain ⟨pre, suf, code, -⟩ := find_split hinstr
    obtain ⟨rfl, rfl, value⟩ := (lib_ok.extra (program ▸ hfun) (by rw [code]; exact List.mem_append_right _ List.mem_cons_self) hx hext).inv
    rw [unsigned_toNat] at hcode
    have inside : o.toNat + 1 + body.length ≤ f.fn_code.length := by
      have := hcode.length_le
      rw [List.length_drop] at this
      have := here.lt
      omega
    have ho : (o + BitVec.ofNat 64 (body.length + 1)).toNat = o.toNat + 1 + body.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have pc : rs' .PC = .Vptr b (o + BitVec.ofNat 64 (body.length + 1)) := by
      have next : rs' .PC = Val.offset_ptr (rs .PC) (POfs.repr (body.length + 1)) := by
        rw [hrs]
        cases res with
        | BR r => cases r <;> first | contradiction | rfl
        | BR_none => rfl
        | BR_splitlong => contradiction
      rw [next, hpc]
      exact congrArg (fun k => Val.Vptr b (o + k)) (BitVec.ofInt_natCast 64 (body.length + 1))
    obtain ⟨s', star, m⟩ := extra_step h hpc hfun hinstr rfl rfl hbody hcode hargs value hrs pc ho
    rcases star_inv (Step zones) star with ⟨rfl, -⟩ | plus
    · refine .inr ⟨?_, rfl, m⟩
      simp only [distance, pc, hpc]
      have := here.lt
      omega
    · exact .inl ⟨s', plus, m⟩
  case EF_memcpy sz al =>
    cases res <;> try contradiction
    obtain ⟨dst, src, rfl⟩ : ∃ dst src, args = [dst, src] := by
      match args, hbody with
      | [dst, src], _ => exact ⟨dst, src, rfl⟩
    rw [unsigned_toNat] at hcode
    have ok := copiesOk_at (checkCode_copies here.placed.check) (n := o.toNat) (k := f.fn_code) (pos := 0) (by
      obtain ⟨pre, suf, e, hn, -⟩ := find_split hinstr
      have : o.toNat = pre.length := by have := unsigned_toNat o; omega
      rw [e, this, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl)
    rw [Nat.zero_add] at ok
    have inside : o.toNat + 1 + body.length ≤ f.fn_code.length := by
      have := hcode.length_le
      rw [List.length_drop] at this
      have := here.lt
      omega
    have ho : (o + BitVec.ofNat 64 (body.length + 1)).toNat = o.toNat + 1 + body.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have pc : rs' .PC = .Vptr b (o + BitVec.ofNat 64 (body.length + 1)) := by
      rw [hrs]
      simp [Expanded.pass, set_res, undef_regs, destroyed_by_builtin, preg_of, Asm.set, hpc, Val.offset_ptr]
      exact congrArg (o + ·) (BitVec.ofInt_natCast 64 (body.length + 1))
    obtain ⟨rfl, s', star, m⟩ := copy_step h hpc hfun hinstr hbody hcode ok (haligned rfl) hargs hext pc ho
      (by
        intro r hr
        simp only [copyTemps, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;>
          simp [hrs, Expanded.pass, set_res, undef_regs, destroyed_by_builtin, preg_of, Asm.set])
      (by
        intro r hr hi
        have h14 := hi .X14 (by decide)
        have h15 := hi .X15 (by decide)
        have h16 := hi .X16 (by decide)
        have h17 := hi .X17 (by decide)
        have h30 := hi .X30 (by decide)
        simp [hrs, Expanded.pass, set_res, undef_regs, destroyed_by_builtin, preg_of, Asm.set, hr, h14, h15, h16, h17, h30])
    rcases star_inv (Step zones) star with ⟨rfl, -⟩ | plus
    · refine .inr ⟨?_, rfl, m⟩
      simp only [distance, pc, hpc]
      have := here.lt
      omega
    · exact .inl ⟨s', plus, m⟩

theorem simulation {size : Int} {p : Asm.Program} (lib_ok : Faithful abi zones img lib size p) {st st' : State} {t : Trace}
    (reach : Reachable abi img.relocation size p st)
    (step : Expanded.Step abi img.relocation (LCC.Genv.globalenv p) st t st')
    (h : Matches zones img lib (LCC.Genv.globalenv p) st s) :
    (∃ s', Plus (Step zones) lib s t s' ∧ Matches zones img lib (LCC.Genv.globalenv p) st' s') ∨
      (distance st' < distance st ∧ t = E0 ∧ Matches zones img lib (LCC.Genv.globalenv p) st' s) := by
  cases step with
  | internal b ofs f i rs m rs' m' hpc hfun hinstr haligned hexec =>
    rcases internal_simulation h hpc hfun hinstr haligned hexec with r | ⟨d, r⟩
    · exact .inl r
    · exact .inr ⟨d, rfl, r⟩
  | builtin b ofs f ef args res rs m vargs t vres rs' m' lbl body hpc hfun hinstr hkept hbody hcode haligned hargs hext hrs =>
    exact builtin_simulation lib_ok rfl h hpc hfun hinstr hkept hbody hcode haligned hargs hext hrs
  | external b ef args result rs m m₁ t rs' m' hpc hfun haligned hargs hstack hext hrs =>
    cases h with
    | @intro A _ _ _ st world pc stack =>
      have here := pc.external b ef hpc hfun
      obtain ⟨a, ha, nz, entry, -⟩ := world.external b ef hfun
      cases here.symm.trans ha
      obtain ⟨A', s', sub, run, next, same, st'⟩ :=
        lib_ok.simulates reach st world (stack_aligned st stack haligned) hpc hfun ha hargs hstack hext
      have world' := (world.mono sub).congr same
      refine .inl ⟨s', plus_one (Step zones) (.library nz entry run), .intro ⟨?_, st'.mem, st'.layout⟩ world' ?_ ?_⟩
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
    (lib_ok : Faithful abi zones img lib size p) (loaded : Loaded zones img lib size p start) :
    ForwardSimulation (Expanded.semantics abi img.relocation size p)
      (semantics zones lib (LCC.Genv.to_senv (LCC.Genv.globalenv p)) start) := by
  refine forward_simulation_star (fun _ => rfl)
    (fun st s => Reachable abi img.relocation size p st ∧ Matches zones img lib (LCC.Genv.globalenv p) st s) ?_ ?_ distance ?_
  · intro st init
    cases init with
    | intro m₀ m stk hmem hstack =>
      obtain ⟨A, hstk, world, mem, layout⟩ := loaded.memory _ _ _ hmem hstack
      have main := (world.linked ⟨⟨[], .Xvoid, cc_default⟩, []⟩ 0).symbol p.prog_main 0 start.pc (by
        simp only [Image.env, Env.symbolAt, loaded.main, Option.map_some]
        exact congrArg some (BitVec.add_zero _))
      refine ⟨start, rfl, ⟨_, E0, .intro m₀ m stk hmem hstack, .refl _⟩,
        .intro ⟨⟨?_, ?_, ?_, ?_⟩, mem, layout⟩ world (world.enter main ?_ rfl) ?_⟩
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
  · rintro st s r ⟨-, h⟩ final
    cases h with
    | intro st world pc stack =>
      cases final with
      | final_state_intro _ _ _ hpc hresult =>
        have : (s.x 0).setWidth 32 = r := (show Rep _ (.Vint r) _ from hresult ▸ st.regs.x .X0)
        rw [← this]
        exact .intro s (pc.null hpc)
  · rintro st t st' step s ⟨⟨st₀, t₀, init, run⟩, h⟩
    have reach : Reachable abi img.relocation size p st' := ⟨st₀, t₀ ** t, init, star_right _ run step rfl⟩
    rcases simulation lib_ok ⟨st₀, t₀, init, run⟩ step h with ⟨s', plus, h'⟩ | ⟨less, e, h'⟩
    · exact .inl ⟨s', plus, reach, h'⟩
    · exact .inr ⟨less, e, reach, h'⟩

end LCC.AArch64.Machine
