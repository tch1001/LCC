/- Simulation of expanded assembly by the machine. -/
import LCC.AArch64.Machine.CopyStep
import LCC.AArch64.Machine.VolatileStep

namespace LCC.AArch64.Machine
open Asm Smallstep

variable {A : Place} {K : Place → Prop} {zones : Zones} {img : Image} {lib : Library} {ge : Genv} {abi : Archi.AbiKind}
  {rs rs' : Regset} {m m' : Mem} {s s' : MState} {f : Function} {b : Block} {o : Ptrofs} {base : Address} {i : Instruction}
  {l : List Inst}

variable [Caller] [ExternalCalls]

omit [Caller] in
omit [ExternalCalls] in
theorem undef_regs_other {r : Preg} {l : List Preg} (h : r ∉ l) (rs : Regset) : undef_regs l rs r = rs r := by
  induction l generalizing rs with
  | nil => rfl
  | cons q l ih =>
    rw [undef_regs, List.foldl_cons]
    exact (ih (fun hm => h (List.mem_cons_of_mem _ hm)) _).trans (if_neg (by rintro rfl; exact h List.mem_cons_self))

omit [Caller] in
omit [ExternalCalls] in
/-- The program counter behind the code of a builtin. -/
theorem mark_pc {ef : ExternalFunction} {res : BuiltinRes Preg} {v : Val} {n : Nat} (hpc : rs .PC = .Vptr b o)
    (hres : (∃ r, res = .BR r ∧ r ≠ .PC) ∨ res = .BR_none) :
    Expanded.pass n (set_res res v (undef_regs (.IR .X16 :: .IR .X30 :: (destroyed_by_builtin ef).map preg_of) rs)) .PC =
      .Vptr b (o + BitVec.ofNat 64 (n + 1)) := by
  have undef : undef_regs (.IR .X16 :: .IR .X30 :: (destroyed_by_builtin ef).map preg_of) rs .PC = rs .PC := by
    refine undef_regs_other ?_ _
    simp only [List.mem_cons, reduceCtorEq, List.mem_map, false_or, not_exists, not_and]
    intro r _ h
    cases r <;> contradiction
  have same : set_res res v (undef_regs (.IR .X16 :: .IR .X30 :: (destroyed_by_builtin ef).map preg_of) rs) .PC = rs .PC := by
    rcases hres with ⟨r, rfl, hr⟩ | rfl
    · exact (if_neg (Ne.symm hr)).trans undef
    · exact undef
  rw [Expanded.pass, Asm.set, if_pos rfl, same, hpc]
  exact congrArg (fun k => Val.Vptr b (o + k)) (BitVec.ofInt_natCast 64 (n + 1))

omit [Caller] in
omit [ExternalCalls] in
theorem lower_volatile {e : Env} {pc : Address} {ef : ExternalFunction} {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg}
    (h : lower e pc (.Pbuiltin ef args res) = some l) (v : volatileAccess (.Pbuiltin ef args res) = true) :
    args.all accessible = true ∧ ((∃ r, res = .BR r ∧ r ≠ .PC) ∨ res = .BR_none) := by
  unfold lower at h
  split at h <;> first | contradiction | skip
  all_goals rename_i heq; cases heq
  all_goals first
    | contradiction
    | (split at h
       · exact ⟨by assumption, by simp⟩
       · contradiction)

/-- Notes for a debugger have no code. The mark in front of a block copy, of a
    volatile access or of a builtin without a meaning in CompCert has none
    either, and the code after it does what the mark says. -/
theorem builtin_simulation {p : Asm.Program} (extra : KnowsExtra p)
    (program : ge = LCC.Genv.globalenv p) {ef : ExternalFunction} {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg}
    {vargs : List Val} {t : Trace} {vres : Val} {lbl : Label} {body : Code}
    (h : Matches K zones img lib ge (.State rs m) s) (hpc : rs .PC = .Vptr b o)
    (hfun : LCC.Genv.find_funct_ptr ge b = some (.Internal f))
    (hinstr : find_instr (POfs.unsigned o) f.fn_code = some (.Pbuiltin ef args res)) (hkept : Expanded.kept ef = true)
    (hbody : Expand.builtinBody lbl ef args res = .ok body) (hcode : body <+: f.fn_code.drop ((POfs.unsigned o).toNat + 1))
    (haligned : Expand.specified ef = true → Expanded.Aligned (rs .SP))
    (hargs : EvalBuiltinArgs (LCC.Genv.to_senv ge) rs (rs .SP) m args vargs)
    (hext : external_call ef (LCC.Genv.to_senv ge) vargs m t vres m')
    (hrs : rs' = Expanded.pass body.length (set_res res vres
      (undef_regs (.IR .X16 :: .IR .X30 :: (destroyed_by_builtin ef).map preg_of) rs))) :
    (∃ s', Plus (Step zones) lib s t s' ∧ Matches K zones img lib ge (.State rs' m') s') ∨
      (distance (.State rs' m') < distance (.State rs m) ∧ t = E0 ∧ Matches K zones img lib ge (.State rs' m') s) := by
  obtain ⟨A, base, st, here, stack, kept⟩ := internal_step h hpc hfun hinstr
  obtain ⟨l, hl, size, -⟩ := here.lower
  obtain ⟨len, -⟩ := checkCode_some here.placed.check
  rw [unsigned_toNat] at hcode
  have ho : (o + BitVec.ofNat 64 (body.length + 1)).toNat = o.toNat + 1 + body.length := by
    have := hcode.length_le
    rw [List.length_drop] at this
    have := here.lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have finish : Expand.specified ef = true → (∃ s', Star (Step zones) lib s E0 s' ∧ Matches K zones img lib ge (.State rs' m') s') → t = E0 →
      rs' .PC = .Vptr b (o + BitVec.ofNat 64 (body.length + 1)) →
      (∃ s', Plus (Step zones) lib s t s' ∧ Matches K zones img lib ge (.State rs' m') s') ∨
        (distance (.State rs' m') < distance (.State rs m) ∧ t = E0 ∧ Matches K zones img lib ge (.State rs' m') s) := by
    rintro - ⟨s', star, m⟩ rfl pc
    rcases star_inv (Step zones) star with ⟨rfl, -⟩ | plus
    · refine .inr ⟨?_, rfl, m⟩
      simp only [distance, pc, hpc]
      have := hcode.length_le
      rw [List.length_drop] at this
      have := here.lt
      omega
    · exact .inl ⟨s', plus, m⟩
  have quiet : volatileAccess (.Pbuiltin ef args res) = true → ∀ b', LCC.Genv.block_is_volatile ge b' = false := fun v =>
    here.world.devices b f hfun (by
      obtain ⟨pre, suf, code, -⟩ := find_split hinstr
      rw [code, List.any_append, List.any_cons, v, Bool.true_or, Bool.or_true])
  cases ef <;> try contradiction
  case EF_vload chunk =>
    obtain ⟨a, rfl⟩ : ∃ a, args = [a] := by
      match args, hbody with
      | [a], _ => exact ⟨a, rfl⟩
    obtain ⟨ok, hres⟩ := lower_volatile hl rfl
    have pc := hrs ▸ mark_pc (ef := .EF_vload chunk) (v := vres) (n := body.length) hpc hres
    have hext : VolatileLoadSem chunk _ vargs m t vres m' := hext
    cases hext with
    | intro bl ofs _ _ _ hload =>
      cases hargs with
      | cons harg rest =>
        cases rest
        cases hload with
        | volatile_load_vol _ _ _ hvol => exact absurd ((quiet rfl bl).symm.trans hvol) (by simp)
        | volatile_load_nonvol _ _ loaded =>
          exact finish rfl (vload_step h hpc hfun hinstr rfl rfl hbody hcode (haligned rfl) (by simpa using ok) harg loaded hrs pc ho) rfl pc
  case EF_vstore chunk =>
    obtain ⟨a, src, rfl⟩ : ∃ a src, args = [a, src] := by
      match args, hbody with
      | [a, src], _ => exact ⟨a, src, rfl⟩
    obtain ⟨ok, hres⟩ := lower_volatile hl rfl
    obtain rfl : res = .BR_none := by cases res <;> first | rfl | contradiction
    have pc := hrs ▸ mark_pc (ef := .EF_vstore chunk) (v := vres) (n := body.length) hpc hres
    have hext : VolatileStoreSem chunk _ vargs m t vres m' := hext
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok
    cases hext with
    | intro bl ofs _ _ _ _ hstore =>
      cases hargs with
      | cons harg rest =>
        cases rest with
        | cons hsrc rest =>
          cases rest
          cases hstore with
          | volatile_store_vol _ _ _ hvol => exact absurd ((quiet rfl bl).symm.trans hvol) (by simp)
          | volatile_store_nonvol _ _ _ stored =>
            exact finish rfl (vstore_step h hpc hfun hinstr rfl rfl hbody hcode (haligned rfl) ok.1 ok.2 harg hsrc stored hrs pc ho) rfl pc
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
    refine .inr ⟨here.closer next, rfl, .intro ⟨regs.nextinstr, st.mem, st.layout⟩ here.world (here.step next ?_ ?_) ?_ kept⟩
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
    obtain ⟨rfl, rfl, value⟩ := (extra (program ▸ hfun) (by rw [code]; exact List.mem_append_right _ List.mem_cons_self) hx hext).inv
    have pc := hrs ▸ mark_pc (ef := .EF_builtin name sg) (v := vres) (n := body.length) hpc (by
      cases res with
      | BR r => cases r <;> first | contradiction | simp
      | BR_none => exact .inr rfl
      | BR_splitlong => contradiction)
    exact finish hkept (extra_step h hpc hfun hinstr rfl rfl hbody hcode hargs value hrs pc ho) rfl pc
  case EF_memcpy sz al =>
    cases res <;> try contradiction
    obtain ⟨dst, src, rfl⟩ : ∃ dst src, args = [dst, src] := by
      match args, hbody with
      | [dst, src], _ => exact ⟨dst, src, rfl⟩
    have ok := copiesOk_at (checkCode_copies here.placed.check) (n := o.toNat) (k := f.fn_code) (pos := 0) (by
      obtain ⟨pre, suf, e, hn, -⟩ := find_split hinstr
      have : o.toNat = pre.length := by have := unsigned_toNat o; omega
      rw [e, this, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl)
    rw [Nat.zero_add] at ok
    have pc := hrs ▸ mark_pc (ef := .EF_memcpy sz al) (v := vres) (n := body.length) hpc (.inr rfl)
    obtain ⟨rfl, moved⟩ := copy_step h hpc hfun hinstr hbody hcode ok (haligned rfl) hargs hext pc ho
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
    exact finish rfl moved rfl pc

theorem simulation {K : Place} {size : Int} {p : Asm.Program} (lib_ok : Faithful abi zones img lib size p) {st st' : State} {t : Trace}
    (reach : Reachable abi img.relocation size p st)
    (step : Expanded.Step abi img.relocation (LCC.Genv.globalenv p) st t st')
    (h : Matches (Extends K) zones img lib (LCC.Genv.globalenv p) st s) :
    (∃ s', Plus (Step zones) lib s t s' ∧ Matches (Extends K) zones img lib (LCC.Genv.globalenv p) st' s') ∨
      (distance st' < distance st ∧ t = E0 ∧ Matches (Extends K) zones img lib (LCC.Genv.globalenv p) st' s) := by
  cases step with
  | internal b ofs f i rs m rs' m' hpc hfun hinstr haligned hexec =>
    rcases internal_simulation h hpc hfun hinstr haligned hexec with r | ⟨d, r⟩
    · exact .inl r
    · exact .inr ⟨d, rfl, r⟩
  | builtin b ofs f ef args res rs m vargs t vres rs' m' lbl body hpc hfun hinstr hkept hbody hcode haligned hargs hext hrs =>
    exact builtin_simulation lib_ok.extra rfl h hpc hfun hinstr hkept hbody hcode haligned hargs hext hrs
  | external b ef args result rs m m₁ t rs' m' hpc hfun haligned hargs hstack hext hrs =>
    cases h with
    | @intro A _ _ _ st world pc stack kept =>
      have here := pc.external b ef hpc hfun
      obtain ⟨a, ha, entry, -⟩ := world.external b ef hfun
      cases here.symm.trans ha
      obtain ⟨A', s', sub, run, next, same, st'⟩ :=
        lib_ok.simulates reach st world (stack_aligned st stack haligned) hpc hfun ha hargs hstack hext
      have world' := (world.mono sub).congr same
      refine .inl ⟨s', plus_one (Step zones) (.library entry run), .intro ⟨?_, st'.mem, st'.layout⟩ world' ?_ ?_ fun b a h => sub b a (kept b a h)⟩
      · rw [hrs]; exact st'.regs.setPC _
      · exact world'.enter ((st.regs.x .X30).mono sub) (by rw [hrs]; simp [Asm.set]) next
      · intro b' o' a' h' ha'
        rw [hrs] at h'
        have h' : rs .SP = .Vptr b' o' := by
          rw [← h', ← external_stack (ef_sig ef) result rs]; simp [Asm.set]
        obtain ⟨a, ha, -⟩ := (show Rep A (.Vptr b' o') s.sp from h' ▸ st.regs.sp)
        cases (sub _ _ ha).symm.trans ha'
        exact stack b' o' _ h' ha

/-- The first states correspond, and the stack block is below the stack
    pointer. Only blocks that exist have addresses. -/
theorem matches_first {p : Asm.Program} {size : Int} {start : MState} {st : State} (loaded : Loaded zones img lib size p start)
    (init : Expanded.InitialState size p st) : ∃ (K : Place) (rs : Regset) (m : Mem) (stk : Block), st = .State rs m ∧ rs .SP = .Vptr stk (POfs.repr size) ∧
      K stk = some (start.sp - POfs.repr size) ∧ Matches (· = K) zones img lib (LCC.Genv.globalenv p) st start ∧
      ∀ b a, K b = some a → Mem.valid_block m b := by
  cases init with
  | intro m₀ m stk hmem hstack =>
    obtain ⟨A, hstk, world, mem, layout, exist⟩ := loaded.memory _ _ _ hmem hstack
    have main := (world.linked ⟨⟨[], .Xvoid, cc_default⟩, []⟩ 0).symbol p.prog_main 0 start.pc (by
      simp only [Image.env, Env.symbolAt, loaded.main, Option.map_some]
      exact congrArg some (BitVec.add_zero _))
    refine ⟨A, _, m, stk, rfl, rfl, hstk,
      .intro ⟨⟨?_, ?_, ?_, ?_⟩, mem, layout⟩ world (world.enter main ?_ rfl) ?_ rfl, exist⟩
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

theorem matches_initial {p : Asm.Program} {size : Int} {start : MState} {st : State} (loaded : Loaded zones img lib size p start)
    (init : Expanded.InitialState size p st) : ∃ (K : Place) (rs : Regset) (m : Mem) (stk : Block), st = .State rs m ∧ rs .SP = .Vptr stk (POfs.repr size) ∧
      K stk = some (start.sp - POfs.repr size) ∧ Matches (Extends K) zones img lib (LCC.Genv.globalenv p) st start :=
  let ⟨K, rs, m, stk, e, sp, place, h, _⟩ := matches_first loaded init
  ⟨K, rs, m, stk, e, sp, place, h.imp fun _ e => e ▸ fun _ _ h => h⟩

/-- The machine runs the loaded program as the semantics of expanded assembly
    says. -/
theorem machine_forward {p : Asm.Program} {size : Int} {start : MState}
    (lib_ok : Faithful abi zones img lib size p) (loaded : Loaded zones img lib size p start) :
    ForwardSimulation (Expanded.semantics abi img.relocation size p)
      (semantics zones lib (LCC.Genv.to_senv (LCC.Genv.globalenv p)) start) := by
  refine forward_simulation_star (fun _ => rfl)
    (fun st s => Reachable abi img.relocation size p st ∧ ∃ K : Place, Matches (Extends K) zones img lib (LCC.Genv.globalenv p) st s) ?_ ?_ distance ?_
  · intro st init
    obtain ⟨K, _, _, _, -, -, -, m⟩ := matches_initial loaded init
    exact ⟨start, rfl, ⟨_, E0, init, .refl _⟩, K, m⟩
  · rintro st s r ⟨-, K, h⟩ final
    cases h with
    | intro st world pc stack _ =>
      cases final with
      | intro _ _ _ hpc hresult =>
        have : (s.x 0).setWidth 32 = r := (show Rep _ (.Vint r) _ from hresult ▸ st.regs.x .X0)
        rw [← this]
        exact .intro s ((pc.outside _ hpc).trans loaded.link.symm)
  · rintro st t st' step s ⟨⟨st₀, t₀, init, run⟩, K, h⟩
    have reach : Reachable abi img.relocation size p st' := ⟨st₀, t₀ ** t, init, star_right _ run step rfl⟩
    rcases simulation lib_ok ⟨st₀, t₀, init, run⟩ step h with ⟨s', plus, h'⟩ | ⟨less, e, h'⟩
    · exact .inl ⟨s', plus.imp fun _ _ _ h => ⟨h, h.ahead loaded.outside⟩, reach, K, h'⟩
    · exact .inr ⟨less, e, reach, K, h'⟩

/-- The same for a part of an execution. The blocks stay where they are. -/
theorem machine_star {K : Place} {p : Asm.Program} {size : Int} (lib_ok : Faithful abi zones img lib size p) {st st' : State} {t : Trace}
    (run : Star (Expanded.Step abi img.relocation) (LCC.Genv.globalenv p) st t st') {s : MState}
    (reach : Reachable abi img.relocation size p st) (h : Matches (Extends K) zones img lib (LCC.Genv.globalenv p) st s) :
    ∃ s', Star (Step zones) lib s t s' ∧ Matches (Extends K) zones img lib (LCC.Genv.globalenv p) st' s' := by
  induction run generalizing s with
  | refl => exact ⟨s, .refl _, h⟩
  | step step _ e ih =>
    obtain ⟨st₀, t₀, init, before⟩ := reach
    have next : Reachable abi img.relocation size p _ := ⟨st₀, t₀ ** _, init, star_right _ before step rfl⟩
    rcases simulation lib_ok ⟨st₀, t₀, init, before⟩ step h with ⟨s₁, plus, h₁⟩ | ⟨-, e', h₁⟩
    · obtain ⟨s', rest, h'⟩ := ih next h₁
      exact ⟨s', star_trans _ (plus_star _ plus) rest e, h'⟩
    · subst e'
      obtain ⟨s', rest, h'⟩ := ih next h₁
      exact ⟨s', e ▸ rest, h'⟩

end LCC.AArch64.Machine
