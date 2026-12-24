/-
  Volatile accesses to ordinary memory.

  An access to a variable that is not declared volatile, through a pointer to
  a volatile type or to a volatile local variable, is a load or store for
  CompCert too. The machine code is one access, after the computation of its
  address. `World.devices` excludes the other case, that of an event.
-/
import LCC.AArch64.Machine.ExtraStep

namespace LCC.AArch64.Machine
open Asm Asmgen Smallstep Expand

variable {A : Place} {K : Place → Prop} {zones : Zones} {img : Image} {lib : Library} {ge : Genv} {rel : Relocation}
  {rs rs' t : Regset} {m m' : Mem} {s s' : MState} {f : Function} {b : Block} {o : Ptrofs} {c : Code}
  {ge' : Senv.T} {chunk : MemoryChunk} {a : BuiltinArg Preg} {v : Val}

theorem accessible_next {sp : Val} (ok : accessible a = true) (h : EvalBuiltinArg ge' rs sp m a v) :
    EvalBuiltinArg ge' (nextinstr rs) sp m a v := by
  have reg : ∀ r, r ≠ .PC → EvalBuiltinArg ge' (nextinstr rs) sp m (.BA r) (rs r) := fun r hr => by
    have : nextinstr rs r = rs r := if_neg hr
    exact this ▸ .eval_BA r
  unfold accessible at ok
  split at ok
  · cases h; exact reg _ (by simp)
  · cases h with
    | eval_BA_addptr _ _ _ _ h₁ h₂ =>
      cases h₁
      cases h₂
      exact .eval_BA_addptr _ _ _ _ (reg _ (by simp)) (.eval_BA_long _)
  · cases h; exact reg _ (by simp)
  · cases h; exact .eval_BA_addrstack _
  · contradiction

/-- The address is in the base register and offset of the last instruction. -/
theorem volatile_setup {access : Iregsp → Ptrofs → Res Instruction} (h : Expand.volatileAccess chunk a access = .ok c)
    (ok : accessible a = true) (hv : EvalBuiltinArg ge' rs (rs .SP) m a v) (hp : v = .Vptr b o) :
    ∃ pre base ofs i t, c = pre ++ [i] ∧ access base ofs = .ok i ∧ Exec rel ge pre rs m t m ∧
      Asm.eval_addressing rel ge (.ADimm base (POfs.to_int64 ofs)) t = .Vptr b o ∧ Keeps [.IR .X16] rs t := by
  have direct : ∀ {base : Iregsp} {ofs : Ptrofs}, Asm.eval_addressing rel ge (.ADimm base (POfs.to_int64 ofs)) rs = .Vptr b o →
      (access base ofs).bind (fun i => .ok [i]) = .ok c →
      ∃ pre base ofs i t, c = pre ++ [i] ∧ access base ofs = .ok i ∧ Exec rel ge pre rs m t m ∧
        Asm.eval_addressing rel ge (.ADimm base (POfs.to_int64 ofs)) t = .Vptr b o ∧ Keeps [.IR .X16] rs t := by
    intro base ofs e h
    cases hi : access base ofs with
    | error => rw [hi] at h; contradiction
    | ok i => rw [hi] at h; cases h; exact ⟨[], base, ofs, i, rs, rfl, hi, .nil, e, .refl _ _⟩
  have offset : ∀ {base : Iregsp} {ofs : Ptrofs}, preg_of_iregsp base ≠ .IR .X16 →
      Asm.eval_addressing rel ge (.ADimm base (POfs.to_int64 ofs)) rs = .Vptr b o →
      (if offset_representable (size_chunk chunk) (POfs.to_int64 ofs) then (access base ofs).bind (fun i => .ok [i])
       else (access (.RR1 .X16) POfs.zero).bind (fun i => .ok (addimm64 (.RR1 .X16) base (POfs.to_int64 ofs) [i]))) = .ok c →
      ∃ pre base ofs i t, c = pre ++ [i] ∧ access base ofs = .ok i ∧ Exec rel ge pre rs m t m ∧
        Asm.eval_addressing rel ge (.ADimm base (POfs.to_int64 ofs)) t = .Vptr b o ∧ Keeps [.IR .X16] rs t := by
    intro base ofs ne e h
    split at h
    · exact direct e h
    · cases hi : access (.RR1 .X16) POfs.zero with
      | error => rw [hi] at h; contradiction
      | ok i =>
        rw [hi] at h
        cases h
        obtain ⟨t, run, val, keep⟩ := exec_addimm64 (rel := rel) (ge := ge) (.RR1 .X16) base (POfs.to_int64 ofs) ne rs m
        refine ⟨addimm64 (.RR1 .X16) base (POfs.to_int64 ofs) [], .RR1 .X16, POfs.zero, i, t, ?_, hi, run, ?_, keep.wider (by simp [preg_of_iregsp])⟩
        · exact addimm64_append _ _ _ _
        · show Val.addl (t (.IR .X16)) _ = _
          have val : t (.IR .X16) = .Vptr b o := val.trans e
          rw [val]
          exact offset_zero (v := .Vptr b o) rfl
  unfold Expand.volatileAccess at h
  dsimp only at h
  split at h
  · rename_i r
    cases hv
    refine direct ?_ h
    show Val.addl (rs (.IR r)) _ = _
    rw [hp]
    exact offset_zero (v := .Vptr b o) rfl
  · rename_i ofs
    cases hv
    refine offset (base := .XSP) (ofs := ofs) (by simp [preg_of_iregsp]) ?_ h
    rw [POfs.to_int64_eq]
    exact (offset_long (rs .SP) ofs hp).trans hp
  · rename_i r ofs
    cases hv with
    | eval_BA_addptr _ _ _ _ h₁ h₂ =>
      cases h₁
      cases h₂
      refine offset (base := .RR1 r) (ofs := POfs.of_int64 ofs) (by simpa [preg_of_iregsp, accessible] using ok) ?_ h
      rw [POfs.to_int64_eq, POfs.of_int64_eq]
      exact hp
  · contradiction

theorem Rep.norm_bool {w : BitVec 64} (h : Rep A v w) : Rep A (Val.norm_bool v) w := by
  unfold Val.norm_bool
  repeat' split
  all_goals first | exact h | trivial

/-- The access of a volatile load. -/
theorem vload_exec {base : Iregsp} {ofs : Ptrofs} {res : BuiltinRes Preg} {i : Instruction}
    (h : vloadAt chunk base ofs res = .ok i) (he : Asm.eval_addressing rel ge (.ADimm base (POfs.to_int64 ofs)) t = .Vptr b o)
    (hl : Mem.loadv chunk m (.Vptr b o) = some v) :
    ∃ d x, res = .BR d ∧ number d = true ∧ (∀ f, Expanded.exec rel ge f i t m = .Next (write t d x) m) ∧
      ∀ A w, Rep A x w → Rep A v w := by
  have word : ∀ {ch : MemoryChunk} {r : Preg} {x : Val}, Mem.loadv ch m (.Vptr b o) = some x →
      Expanded.load rel ge ch (.ADimm base (POfs.to_int64 ofs)) r t m = .Next (write t r x) m := by
    intro ch r x hx
    simp only [Expanded.load, Expanded.writesBack, reduceCtorEq, if_false, Expanded.address, he, hx]
  have other : ∀ {ch : MemoryChunk} {g : Val → Val} {r : Preg} {x : Val}, Mem.loadv ch m (.Vptr b o) = some x →
      exec_load rel ge ch g (.ADimm base (POfs.to_int64 ofs)) r t m = .Next (write t r (g x)) m := by
    intro ch g r x hx
    simp only [exec_load, he, hx]
  unfold vloadAt at h
  dsimp only at h
  split at h <;> cases h
  · have : Mem.loadv .Mbool m (.Vptr b o) = Option.map Val.norm_bool (Mem.loadv .Mint8unsigned m (.Vptr b o)) := by
      simp only [Mem.loadv, size_chunk]
      split
      · exact Mem.load_bool_int8_unsigned m b _
      · rfl
    rw [this] at hl
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact ⟨_, x, rfl, rfl, fun _ => word hx, fun A w h => h.norm_bool⟩
  · exact ⟨_, v, rfl, rfl, fun _ => word hl, fun _ _ h => h⟩
  · exact ⟨_, v, rfl, rfl, fun _ => other hl, fun _ _ h => h⟩
  · exact ⟨_, v, rfl, rfl, fun _ => word hl, fun _ _ h => h⟩
  · exact ⟨_, v, rfl, rfl, fun _ => other hl, fun _ _ h => h⟩
  · exact ⟨_, v, rfl, rfl, fun _ => word hl, fun _ _ h => h⟩
  · exact ⟨_, v, rfl, rfl, fun _ => word hl, fun _ _ h => h⟩
  · exact ⟨_, v, rfl, rfl, fun _ => other hl, fun _ _ h => h⟩
  · exact ⟨_, v, rfl, rfl, fun _ => other hl, fun _ _ h => h⟩

theorem storev_similar {ch : MemoryChunk} (size : size_chunk chunk = size_chunk ch)
    (h : Mem.store chunk m b (POfs.unsigned o) v = Mem.store ch m b (POfs.unsigned o) v) :
    Mem.storev chunk m (.Vptr b o) v = Mem.storev ch m (.Vptr b o) v := by
  simp only [Mem.storev, size, h]

/-- The access of a volatile store. -/
theorem vstore_exec {base : Iregsp} {ofs : Ptrofs} {src : BuiltinArg Preg} {i : Instruction}
    (h : vstoreAt chunk base ofs src = .ok i) (he : Asm.eval_addressing rel ge (.ADimm base (POfs.to_int64 ofs)) t = .Vptr b o) :
    ∃ r, src = .BA r ∧ r ≠ .PC ∧ (Mem.storev chunk m (.Vptr b o) (t r) = some m' →
      ∀ f, Expanded.exec rel ge f i t m = .Next (nextinstr t) m') := by
  have word : ∀ {ch : MemoryChunk} {r : Preg}, Mem.storev ch m (.Vptr b o) (t r) = some m' →
      Expanded.store rel ge ch (.ADimm base (POfs.to_int64 ofs)) r t m = .Next (nextinstr t) m' := by
    intro ch r hx
    simp only [Expanded.store, Expanded.writesBack, reduceCtorEq, if_false, Expanded.address, he, hx]
  have other : ∀ {ch : MemoryChunk} {r : Preg}, Mem.storev ch m (.Vptr b o) (t r) = some m' →
      exec_store rel ge ch (.ADimm base (POfs.to_int64 ofs)) (t r) t m = .Next (nextinstr t) m' := by
    intro ch r hx
    simp only [exec_store, he, hx]
  unfold vstoreAt at h
  dsimp only at h
  split at h <;> cases h
  · exact ⟨_, rfl, by simp, fun hs _ => word (by rwa [storev_similar (chunk := .Mbool) (ch := .Mint8unsigned) rfl (Mem.store_bool_unsigned_8 m b _ _)] at hs)⟩
  · exact ⟨_, rfl, by simp, fun hs _ => word (by rwa [storev_similar (chunk := .Mint8signed) (ch := .Mint8unsigned) rfl (Mem.store_signed_unsigned_8 m b _ _)] at hs)⟩
  · exact ⟨_, rfl, by simp, fun hs _ => word hs⟩
  · exact ⟨_, rfl, by simp, fun hs _ => word (by rwa [storev_similar (chunk := .Mint16signed) (ch := .Mint16unsigned) rfl (Mem.store_signed_unsigned_16 m b _ _)] at hs)⟩
  · exact ⟨_, rfl, by simp, fun hs _ => word hs⟩
  · exact ⟨_, rfl, by simp, fun hs _ => word hs⟩
  · exact ⟨_, rfl, by simp, fun hs _ => word hs⟩
  · exact ⟨_, rfl, by simp, fun hs _ => other hs⟩
  · exact ⟨_, rfl, by simp, fun hs _ => other hs⟩

theorem aligned_next (h : Expanded.Aligned (rs .SP)) (keep : Keeps [.IR .X16] (nextinstr rs) t) : Expanded.Aligned (t .SP) := by
  rw [keep .SP (by simp) (by simp)]
  rwa [show nextinstr rs .SP = rs .SP by simp [nextinstr, Asm.set]]

/-- A whole volatile load of ordinary memory. -/
theorem vload_step {res : BuiltinRes Preg} {blk : Block} {o' : Ptrofs} {i : Instruction} {body : Code}
    (h : Matches K zones img lib ge (.State rs m) s) (hpc : rs .PC = .Vptr blk o)
    (hf : LCC.Genv.find_funct_ptr ge blk = some (.Internal f)) (hinstr : find_instr (POfs.unsigned o) f.fn_code = some i)
    (size : Expand.byteSize i = 0) (plain : setsFlags i = false)
    (hbody : Expand.volatileAccess chunk a (vloadAt chunk · · res) = .ok body) (seg : Segment f (o.toNat + 1) body)
    (al : Expanded.Aligned (rs .SP)) (ok : accessible a = true) {q : Ptrofs}
    (harg : EvalBuiltinArg ge' rs (rs .SP) m a (.Vptr b q)) (hl : Mem.loadv chunk m (.Vptr b q) = some v)
    (hrs : rs' = Expanded.pass body.length (set_res res v (undef_regs [.IR .X16, .IR .X30] rs)))
    (pc : rs' .PC = .Vptr blk o') (ho : o'.toNat = o.toNat + 1 + body.length) :
    ∃ s', Star (Step zones) lib s E0 s' ∧ Matches K zones img lib ge (.State rs' m) s' := by
  have sp : nextinstr rs .SP = rs .SP := by simp [nextinstr, Asm.set]
  obtain ⟨pre, base, ofs, j, t, rfl, hj, run, he, keep⟩ :=
    volatile_setup (rel := img.relocation) (ge := ge) hbody ok (sp ▸ accessible_next ok harg) rfl
  obtain ⟨d, x, rfl, hd, hx, hv⟩ := vload_exec hj he hl
  have hd' : d ≠ .PC := by rintro rfl; cases hd
  have last : Exec img.relocation ge [j] t m (write t d x) m :=
    .one hx (fun _ => aligned_next al keep) (by simp [write, nextinstr, Asm.set, Ne.symm hd'])
  have after : ∀ r, r ≠ .PC → rs' r = if r = d then v else undef_regs [.IR .X16, .IR .X30] rs r := fun r hr => by
    rw [hrs]; exact if_neg hr
  have there : ∀ r, r ≠ .PC → r ≠ d → r ≠ .IR .X16 → write t d x r = rs r := by
    intro r hr hrd h16
    rw [Keeps.write t d x r hr (by simpa using hrd), keep r hr (by simpa using h16)]
    exact if_neg hr
  have others : ∀ r, r ≠ .PC → r ≠ d → rs' r = .Vundef ∨ rs' r = write t d x r := by
    intro r hr hrd
    rw [after r hr, if_neg hrd]
    by_cases h16 : r = .IR .X16
    · subst h16; exact .inl rfl
    · rw [there r hr hrd h16]; exact scratch rs r
  refine mark_step h hpc hf hinstr size plain seg (run.append last) pc ho (fun r hn A w hw => ?_) fun r hn hr =>
    others r hr (by rintro rfl; rw [hd] at hn; cases hn)
  have hr : r ≠ .PC := by rintro rfl; cases hn
  by_cases hrd : r = d
  · subst hrd
    rw [after r hr, if_pos rfl]
    refine hv A w ?_
    simpa [write, nextinstr, Asm.set, hr] using hw
  · rcases others r hr hrd with e | e <;> rw [e]
    · trivial
    · exact hw

/-- A whole volatile store to ordinary memory. -/
theorem vstore_step {src : BuiltinArg Preg} {blk : Block} {o' : Ptrofs} {i : Instruction} {body : Code}
    (h : Matches K zones img lib ge (.State rs m) s) (hpc : rs .PC = .Vptr blk o)
    (hf : LCC.Genv.find_funct_ptr ge blk = some (.Internal f)) (hinstr : find_instr (POfs.unsigned o) f.fn_code = some i)
    (size : Expand.byteSize i = 0) (plain : setsFlags i = false)
    (hbody : Expand.volatileAccess chunk a (vstoreAt chunk · · src) = .ok body) (seg : Segment f (o.toNat + 1) body)
    (al : Expanded.Aligned (rs .SP)) (ok : accessible a = true) (ok' : accessible src = true) {q : Ptrofs}
    (harg : EvalBuiltinArg ge' rs (rs .SP) m a (.Vptr b q)) (hsrc : EvalBuiltinArg ge' rs (rs .SP) m src v)
    (hs : Mem.storev chunk m (.Vptr b q) v = some m')
    (hrs : rs' = Expanded.pass body.length (undef_regs [.IR .X16, .IR .X30] rs))
    (pc : rs' .PC = .Vptr blk o') (ho : o'.toNat = o.toNat + 1 + body.length) :
    ∃ s', Star (Step zones) lib s E0 s' ∧ Matches K zones img lib ge (.State rs' m') s' := by
  have sp : nextinstr rs .SP = rs .SP := by simp [nextinstr, Asm.set]
  obtain ⟨pre, base, ofs, j, t, rfl, hj, run, he, keep⟩ :=
    volatile_setup (rel := img.relocation) (ge := ge) hbody ok (sp ▸ accessible_next ok harg) rfl
  obtain ⟨r, rfl, hr, hx⟩ := vstore_exec (m := m) (m' := m') hj he
  have h16 : r ≠ .IR .X16 := by rintro rfl; simp [accessible] at ok'
  have there : ∀ r, r ≠ .PC → r ≠ .IR .X16 → t r = rs r := by
    intro r hr h16
    rw [keep r hr (by simpa using h16)]
    exact if_neg hr
  cases hsrc
  have last : Exec img.relocation ge [j] t m (nextinstr t) m' :=
    .one (hx (by rw [there r hr h16]; exact hs)) (fun _ => aligned_next al keep) (by simp [nextinstr, Asm.set])
  have others : ∀ r, r ≠ .PC → rs' r = .Vundef ∨ rs' r = nextinstr t r := by
    intro r hr
    have e : rs' r = undef_regs [.IR .X16, .IR .X30] rs r := by rw [hrs]; exact if_neg hr
    have e' : nextinstr t r = t r := if_neg hr
    rw [e, e']
    by_cases h16 : r = .IR .X16
    · subst h16; exact .inl rfl
    · rw [there r hr h16]; exact scratch rs r
  refine mark_step h hpc hf hinstr size plain seg (run.append last) pc ho (fun r hn A w hw => ?_) fun r _ hr => others r hr
  rcases others r (by rintro rfl; cases hn) with e | e <;> rw [e]
  · trivial
  · exact hw

end LCC.AArch64.Machine
