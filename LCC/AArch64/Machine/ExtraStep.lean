/-
  The builtins of `ExtraBuiltins` on the machine: their code does what
  `ExtraBuiltin.sem` says.
-/
import LCC.AArch64.Machine.CopySetup
import LCC.AArch64.ExpandBuiltin

namespace LCC.AArch64.Machine
open Asm Asmgen Smallstep Expand

variable {A : Place} {K : Place → Prop} {zones : Zones} {img : Image} {lib : Library} {ge : Genv} {rel : Relocation}
  {rs rs' t : Regset} {m m' : Mem} {s s' : MState} {f : Function} {b : Block} {o : Ptrofs} {c : Code}

/-- A register for numbers. -/
def number : Preg → Bool
  | .IR _ | .FR _ => true
  | _ => false

/-- The machine still corresponds to a program that knows less about the
    contents of its registers. -/
theorem Matches.weaken (h : Matches K zones img lib ge (.State t m) s) (pc : rs' .PC = t .PC)
    (numbers : ∀ r, number r = true → ∀ A w, Rep A (t r) w → Rep A (rs' r) w)
    (others : ∀ r, number r = false → r ≠ .PC → rs' r = .Vundef ∨ rs' r = t r) : Matches K zones img lib ge (.State rs' m) s := by
  cases h with
  | intro st world rel stack kept =>
    have bit : ∀ {c : Crbit} {x : Bool}, Bit (t (.CR c)) x → Bit (rs' (.CR c)) x := by
      intro c x h
      rcases others (.CR c) rfl (by simp) with e | e <;> rw [e]
      · exact .undef _
      · exact h
    refine .intro ⟨⟨fun r => numbers _ rfl _ _ (st.regs.x r), fun r => numbers _ rfl _ _ (st.regs.d r), ?_,
      ⟨bit st.regs.flags.n, bit st.regs.flags.z, bit st.regs.flags.v⟩⟩, st.mem, st.layout⟩ world ⟨?_, ?_, ?_⟩ ?_ kept
    · rcases others .SP rfl (by simp) with e | e <;> rw [e]
      · trivial
      · exact st.regs.sp
    · intro b o f hp hf
      obtain ⟨base, hb, next, carry⟩ := rel.internal b o f (pc.symm.trans hp) hf
      exact ⟨base, hb, next, fun h => bit (carry h)⟩
    · rw [pc]; exact rel.external
    · rw [pc]; exact rel.outside
    · intro b o a h ha
      rcases others .SP rfl (by simp) with e | e <;> rw [e] at h
      · cases h
      · exact stack b o a h ha

/-- The value of the builtin is in register `d`. -/
structure Computes (d : Preg) (v : Val) (rs t : Regset) : Prop where
  number : number d = true
  other : ∀ r, r ≠ .PC → r ≠ d → t r = rs r
  result : ∀ A w, Rep A (t d) w → Rep A v w

theorem Computes.one {i : Instruction} {r : Preg} {v x : Val} (hn : Machine.number r = true)
    (h : ∀ f, Expanded.exec rel ge f i rs m = .Next (write rs r x) m) (al : Expanded.usesSP i = false)
    (hv : ∀ A w, Rep A x w → Rep A v w) : ∃ t, Exec rel ge [i] rs m t m ∧ Computes r v rs t := by
  obtain ⟨t, run, val, keep⟩ := exec_write (by rintro rfl; cases hn) h al
  exact ⟨t, run, hn, fun r' h' ne => keep r' h' (by simpa using ne), val ▸ hv⟩

theorem two_args {ge : Senv.T} {sp : Val} {r₁ r₂ : Preg} {vs : List Val}
    (h : EvalBuiltinArgs ge rs sp m [.BA r₁, .BA r₂] vs) : vs = [rs r₁, rs r₂] := by
  cases h with
  | cons h t => cases h; cases t with | cons h t => cases h; cases t; rfl

theorem three_args {ge : Senv.T} {sp : Val} {r₁ r₂ r₃ : Preg} {vs : List Val}
    (h : EvalBuiltinArgs ge rs sp m [.BA r₁, .BA r₂, .BA r₃] vs) : vs = [rs r₁, rs r₂, rs r₃] := by
  cases h with
  | cons h t => cases h; cases t with | cons h t => cases h; cases t with | cons h t => cases h; cases t; rfl

theorem extra_runs {b : ExtraBuiltin} {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg} {ge' : Senv.T} {sp : Val}
    {vs : List Val} {v : Val} (body : extraBody b args res = .ok c) (hargs : EvalBuiltinArgs ge' rs sp m args vs)
    (hv : b.sem.bs_sem vs = some v) (rel : Relocation) (ge : Genv) :
    ∃ t, Exec rel ge c rs m t m ∧ ((∃ d, res = .BR d ∧ Computes d v rs t) ∨ v = .Vundef ∧ ∀ r, r ≠ .PC → t r = rs r) := by
  have int : ∀ {i : Instruction} {r : Ireg} {x : Val}, (∀ f, Expanded.exec rel ge f i rs m = .Next (write rs (.IR r) x) m) →
      Expanded.usesSP i = false → (∀ A w, Rep A x w → Rep A v w) → ∃ t, Exec rel ge [i] rs m t m ∧
        ((∃ d, BuiltinRes.BR (.IR r) = .BR d ∧ Computes d v rs t) ∨ v = .Vundef ∧ ∀ r, r ≠ .PC → t r = rs r) := fun h al hv =>
    let ⟨t, run, h⟩ := Computes.one rfl h al hv
    ⟨t, run, .inl ⟨_, rfl, h⟩⟩
  have float : ∀ {i : Instruction} {r : Freg} {x : Val}, (∀ f, Expanded.exec rel ge f i rs m = .Next (write rs (.FR r) x) m) →
      Expanded.usesSP i = false → (∀ A w, Rep A x w → Rep A v w) → ∃ t, Exec rel ge [i] rs m t m ∧
        ((∃ d, BuiltinRes.BR (.FR r) = .BR d ∧ Computes d v rs t) ∨ v = .Vundef ∧ ∀ r, r ≠ .PC → t r = rs r) := fun h al hv =>
    let ⟨t, run, h⟩ := Computes.one rfl h al hv
    ⟨t, run, .inl ⟨_, rfl, h⟩⟩
  unfold extraBody at body
  dsimp only at body
  split at body <;> cases body
  case h_1 sz a r =>
    cases one_arg hargs
    refine int (r := r) (fun _ => rfl) rfl fun A w h => ?_
    cases sz <;> cases hv <;> generalize rs (.IR a) = x at h <;> cases x <;> first | exact h | trivial | (cases h; rfl)
  case h_2 sz a r =>
    cases one_arg hargs
    refine int (r := r) (fun _ => rfl) rfl fun A w h => ?_
    cases sz <;> cases hv <;> generalize rs (.IR a) = x at h <;> cases x <;> first | exact h | trivial | (cases h; rfl)
  case h_3 sz a r =>
    cases one_arg hargs
    obtain ⟨t, run, val, keep⟩ := exec_write (rel := rel) (ge := ge) (m := m) (rs := rs)
      (i := .Prbit (if sz then .X else .W) r a) (r := .IR r) (by simp) (fun _ => rfl) rfl
    obtain ⟨u, run', val', keep'⟩ := exec_write (rel := rel) (ge := ge) (m := m) (rs := t)
      (i := .Pclz (if sz then .X else .W) r r) (r := .IR r) (by simp) (fun _ => rfl) rfl
    refine ⟨u, run.append run', .inl ⟨_, rfl, rfl, fun q h ne => (keep.trans keep') q h (by simpa using ne), fun A w h => ?_⟩⟩
    rw [val', val] at h
    cases sz <;> cases hv <;> generalize rs (.IR a) = x at h <;> cases x <;> first | exact h | trivial | (cases h; rfl)
  case h_4 a b c r | h_5 a b c r | h_6 a b c r | h_7 a b c r =>
    cases three_args hargs
    refine float (r := r) (fun _ => rfl) rfl fun A w h => ?_
    cases hv
    generalize rs (.FR a) = x at h
    generalize rs (.FR b) = y at h
    generalize rs (.FR c) = z at h
    cases x <;> cases y <;> cases z <;> first | exact h | trivial
  case h_8 a b r | h_9 a b r =>
    cases two_args hargs
    refine float (r := r) (fun _ => rfl) rfl fun A w h => ?_
    cases hv
    generalize rs (.FR a) = x at h
    generalize rs (.FR b) = y at h
    cases x <;> cases y <;> first | exact h | trivial
  case h_10 =>
    cases hargs
    cases hv
    exact ⟨rs, .nil, .inr ⟨rfl, fun _ _ => rfl⟩⟩
  case h_11 =>
    cases hargs
    cases hv
    exact ⟨_, .one (fun _ => rfl) (fun h => by cases h) rfl, .inr ⟨rfl, fun r hr => if_neg hr⟩⟩

theorem set_res_undef (res : BuiltinRes Preg) (rs : Regset) (r : Preg) :
    set_res res .Vundef rs r = rs r ∨ set_res res .Vundef rs r = .Vundef := by
  induction res generalizing rs with
  | BR q => by_cases h : r = q <;> simp [set_res, Asm.set, h]
  | BR_none => exact .inl rfl
  | BR_splitlong hi lo ih₁ ih₂ =>
    rcases ih₂ (set_res hi .Vundef rs) with h | h
    · rcases ih₁ rs with h' | h'
      · exact .inl (h.trans h')
      · exact .inr (h.trans h')
    · exact .inr h

theorem extra_arguments {b : ExtraBuiltin} {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg}
    (body : extraBody b args res = .ok c) : ∀ a ∈ args, ∃ r, a = .BA r ∧ r ≠ .PC := by
  unfold extraBody at body
  dsimp only at body
  split at body <;> cases body <;> simp

theorem registers_next {args : List (BuiltinArg Preg)} {ge' : Senv.T} {sp : Val} {vs : List Val}
    (all : ∀ a ∈ args, ∃ r, a = .BA r ∧ r ≠ .PC) (h : EvalBuiltinArgs ge' rs sp m args vs) :
    EvalBuiltinArgs ge' (nextinstr rs) sp m args vs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    obtain ⟨r, rfl, hr⟩ := all _ List.mem_cons_self
    refine .cons ?_ (ih fun a ha => all a (List.mem_cons_of_mem _ ha))
    cases h
    have : nextinstr rs r = rs r := if_neg hr
    exact this ▸ .eval_BA r

/-- Control passes over an instruction without code. -/
theorem Matches.skip {blk : Block} {i : Instruction} (h : Matches K zones img lib ge (.State rs m) s) (hpc : rs .PC = .Vptr blk o)
    (hf : LCC.Genv.find_funct_ptr ge blk = some (.Internal f)) (hinstr : find_instr (POfs.unsigned o) f.fn_code = some i)
    (size : Expand.byteSize i = 0) (plain : setsFlags i = false) :
    Matches K zones img lib ge (.State (nextinstr rs) m) s ∧ nextinstr rs .PC = .Vptr blk (o + 1) ∧ (o + 1).toNat = o.toNat + 1 := by
  obtain ⟨A, base, st, here, stack, kept⟩ := internal_step h hpc hf hinstr
  have next : nextinstr rs .PC = Val.offset_ptr (rs .PC) POfs.one := by simp [nextinstr, Asm.set]
  refine ⟨.intro ⟨st.regs.nextinstr, st.mem, st.layout⟩ here.world
    (here.step next (by simp [size]) fun _ h => (by simpa [plain] using h : Bit (rs (.CR .CC)) s.flags.c)) stack kept, ?_,
    succ_toNat (checkCode_some here.placed.check).1 here.lt⟩
  rw [next, hpc]
  rfl

/-- The code behind a mark runs. The program may know less than the machine
    about the registers afterwards. -/
theorem mark_step {blk : Block} {o' : Ptrofs} {i : Instruction} {body : Code}
    (h : Matches K zones img lib ge (.State rs m) s) (hpc : rs .PC = .Vptr blk o)
    (hf : LCC.Genv.find_funct_ptr ge blk = some (.Internal f)) (hinstr : find_instr (POfs.unsigned o) f.fn_code = some i)
    (size : Expand.byteSize i = 0) (plain : setsFlags i = false) (seg : Segment f (o.toNat + 1) body)
    (run : Exec img.relocation ge body (nextinstr rs) m t m')
    (pc : rs' .PC = .Vptr blk o') (ho : o'.toNat = o.toNat + 1 + body.length)
    (numbers : ∀ r, number r = true → ∀ A w, Rep A (t r) w → Rep A (rs' r) w)
    (others : ∀ r, number r = false → r ≠ .PC → rs' r = .Vundef ∨ rs' r = t r) :
    ∃ s', Star (Step zones) lib s E0 s' ∧ Matches K zones img lib ge (.State rs' m') s' := by
  obtain ⟨h₀, next, succ⟩ := h.skip hpc hf hinstr size plain
  obtain ⟨s₁, o₁, star, h₁, pc₁, e₁⟩ := Exec.runs run h₀ next hf (succ ▸ seg)
  refine ⟨s₁, star, h₁.weaken ?_ numbers others⟩
  rw [pc, pc₁]
  exact congrArg (Val.Vptr blk) (BitVec.eq_of_toNat_eq (by rw [ho, e₁, succ]))

/-- Registers that a builtin may change. -/
theorem scratch (rs : Regset) (r : Preg) :
    undef_regs [.IR .X16, .IR .X30] rs r = .Vundef ∨ undef_regs [.IR .X16, .IR .X30] rs r = rs r := by
  simp only [undef_regs, List.foldl, Asm.set]
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · exact .inr rfl

/-- The whole builtin. -/
theorem extra_step {b : ExtraBuiltin} {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg} {ge' : Senv.T}
    {vargs : List Val} {v : Val} {body : Code} {blk : Block} {o' : Ptrofs} {i : Instruction}
    (h : Matches K zones img lib ge (.State rs m) s) (hpc : rs .PC = .Vptr blk o)
    (hf : LCC.Genv.find_funct_ptr ge blk = some (.Internal f)) (hinstr : find_instr (POfs.unsigned o) f.fn_code = some i)
    (size : Expand.byteSize i = 0) (plain : setsFlags i = false)
    (hbody : extraBody b args res = .ok body) (seg : Segment f (o.toNat + 1) body)
    (hargs : EvalBuiltinArgs ge' rs (rs .SP) m args vargs) (hv : b.sem.bs_sem vargs = some v)
    (hrs : rs' = Expanded.pass body.length (set_res res v (undef_regs [.IR .X16, .IR .X30] rs)))
    (pc : rs' .PC = .Vptr blk o') (ho : o'.toNat = o.toNat + 1 + body.length) :
    ∃ s', Star (Step zones) lib s E0 s' ∧ Matches K zones img lib ge (.State rs' m) s' := by
  obtain ⟨t, run, eff⟩ := extra_runs hbody (registers_next (extra_arguments hbody) hargs) hv img.relocation ge
  have same : ∀ r, r ≠ .PC → nextinstr rs r = rs r := fun r hr => if_neg hr
  have before : ∀ r, r ≠ .PC → rs' r = set_res res v (undef_regs [.IR .X16, .IR .X30] rs) r := fun r hr => by
    rw [hrs]; exact if_neg hr
  -- Outside the register of the result, a register is lost or as before.
  have others : ∀ r, r ≠ .PC → number r = false ∨ res ≠ .BR r → rs' r = .Vundef ∨ rs' r = t r := by
    intro r hr hd
    rw [before r hr]
    rcases eff with ⟨d, rfl, eff⟩ | ⟨rfl, eff⟩
    · have ne : r ≠ d := by
        rintro rfl
        rcases hd with hd | hd
        · rw [eff.number] at hd; cases hd
        · exact hd rfl
      have : set_res (.BR d) v (undef_regs [.IR .X16, .IR .X30] rs) r = undef_regs [.IR .X16, .IR .X30] rs r := if_neg ne
      rw [this, eff.other r hr ne, same r hr]
      exact scratch rs r
    · rw [eff r hr, same r hr]
      rcases set_res_undef res (undef_regs [.IR .X16, .IR .X30] rs) r with e | e <;> rw [e]
      · exact scratch rs r
      · exact .inl rfl
  refine mark_step h hpc hf hinstr size plain seg run pc ho (fun r hn A w hw => ?_) fun r hn hr => others r hr (.inl hn)
  · have hr : r ≠ .PC := by rintro rfl; cases hn
    by_cases hd : res = .BR r
    · rcases eff with ⟨d, e, eff⟩ | ⟨rfl, eff⟩
      · cases hd.symm.trans e
        rw [before r hr, hd]
        have : set_res (.BR r) v (undef_regs [.IR .X16, .IR .X30] rs) r = v := if_pos rfl
        rw [this]
        exact eff.result A w hw
      · rw [before r hr, hd]
        have : set_res (.BR r) .Vundef (undef_regs [.IR .X16, .IR .X30] rs) r = .Vundef := if_pos rfl
        rw [this]
        trivial
    · rcases others r hr (.inr hd) with e | e <;> rw [e]
      · trivial
      · exact hw

end LCC.AArch64.Machine
