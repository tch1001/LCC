/-
  The addresses of a copying sequence. They are computed by ordinary
  instructions, so their meaning comes from `Expanded` and the simulation.
-/
import LCC.AArch64.Machine.CopyMemory
import LCC.AArch64.ExpandFrames
import LCC.AArch64.ExpandCode

namespace LCC.AArch64.Machine
open Asm Asmgen Smallstep Expand

variable {A : Place} {fixed : Address → Prop} {img : Image} {lib : Library} {ge : Genv} {rel : Relocation}
  {rs rs' t : Regset} {m m' : Mem} {s s' : MState} {f : Function} {b : Block} {o : Ptrofs} {c : Code}

theorem find_get {n : Nat} {i : Instruction} (h : c[n]? = some i) : find_instr (n : Int) c = some i := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  have e : c = c.take n ++ i :: c.drop (n + 1) := by
    rw [← (List.getElem?_eq_some_iff.mp h).2, List.getElem_cons_drop, List.take_append_drop]
  have len : list_length_z (c.take n) = (n : Int) := by
    simp only [list_length_z, List.length_take]; omega
  rw [e, ← len]
  exact find_instr_append _ _ _

/-- Straight-line code runs on the machine as in `Expanded`. -/
theorem Exec.runs (run : Exec img.relocation ge c rs m t m') : ∀ {s : MState} {o : Ptrofs},
    Matches fixed img lib ge (.State rs m) s → rs .PC = .Vptr b o → LCC.Genv.find_funct_ptr ge b = some (.Internal f) →
      Segment f o.toNat c → ∃ s' o', Star Step lib s E0 s' ∧ Matches fixed img lib ge (.State t m') s' ∧
        t .PC = .Vptr b o' ∧ o'.toNat = o.toNat + c.length := by
  induction run with
  | nil => intro s o h pc _ _; exact ⟨s, o, .refl _, h, pc, rfl⟩
  | @cons i c rs m rs₁ m₁ rs₂ m₂ hx al next _ ih =>
    intro s o h pc hf seg
    have hi : find_instr (POfs.unsigned o) f.fn_code = some i := by
      have := find_get seg.head
      rwa [← unsigned_toNat, show ((POfs.unsigned o).toNat : Int) = POfs.unsigned o from
        Int.toNat_of_nonneg (Int.natCast_nonneg _)] at this
    obtain ⟨A, base, -, here, -⟩ := internal_step h pc hf hi
    have succ := succ_toNat (checkCode_some here.placed.check).1 here.lt
    rw [pc] at next
    have go : ∀ {s₁}, Star Step lib s E0 s₁ → Matches fixed img lib ge (.State rs₁ m₁) s₁ → ∃ s' o', Star Step lib s E0 s' ∧
        Matches fixed img lib ge (.State rs₂ m₂) s' ∧ rs₂ .PC = .Vptr b o' ∧ o'.toNat = o.toNat + (i :: c).length := by
      intro s₁ run h₁
      obtain ⟨s', o', run', h', pc', e⟩ := ih h₁ next hf (by rw [succ]; exact seg.tail)
      exact ⟨s', o', star_trans Step run run' rfl, h', pc', by rw [e, succ, List.length_cons]; omega⟩
    rcases internal_simulation h pc hf hi al (hx f) with ⟨s₁, run, h₁⟩ | ⟨-, h₁⟩
    · exact go (plus_star Step run) h₁
    · exact go (.refl _) h₁

/-! ## Arguments -/

/-- Address of an argument of a copy. -/
def argument (rs : Regset) : BuiltinArg Preg → Val
  | .BA r => rs r
  | .BA_addrstack ofs => Val.offset_ptr (rs .SP) ofs
  | _ => .Vundef

/-- Registers that hold an argument are not used by the copy. -/
def argumentOk : BuiltinArg Preg → Bool
  | .BA (.IR r) => r != .X16 && r != .X30
  | .BA_addrstack _ => true
  | _ => false

theorem argument_eval {ge : Senv.T} {a : BuiltinArg Preg} {v : Val} (ok : argumentOk a = true)
    (h : EvalBuiltinArg ge rs (rs .SP) m a v) : v = argument rs a := by
  cases h <;> first | rfl | contradiction

theorem offset_zero {v : Val} {b : Block} {o : Ptrofs} (h : v = .Vptr b o) : Val.offset_ptr v POfs.zero = v := by
  subst h
  simp [Val.offset_ptr, POfs.add, I64.add, POfs.zero, I64.zero, I64.repr]

theorem offset_long (v : Val) (o : Ptrofs) {b : Block} {o' : Ptrofs} (h : Val.offset_ptr v o = .Vptr b o') :
    Val.addl v (.Vlong o) = Val.offset_ptr v o := by
  cases v <;> simp only [Val.offset_ptr] at h <;> first | contradiction | skip
  simp only [Val.addl, LCC.Archi.ptr64, if_true, Val.offset_ptr, POfs.of_int64_eq]

/-- What the first instructions of a small copy do. -/
theorem small_setup {sz : Int} {a : BuiltinArg Preg} {tmp : Ireg} {b : Iregsp} {o : Ptrofs}
    (h : memcpy_small_arg sz a tmp = .ok (c, b, o)) (rs : Regset) (m : Mem) {b' : Block} {o' : Ptrofs}
    (hv : argument rs a = .Vptr b' o') :
    ∃ t, Exec rel ge c rs m t m ∧ Val.offset_ptr (t (preg_of_iregsp b)) o = argument rs a ∧ Keeps [.IR tmp, .IR .X16] rs t ∧
      ((t = rs ∧ ((∃ r, a = .BA (.IR r) ∧ b = .RR1 r) ∨ b = .XSP)) ∨ b = .RR1 tmp ∧ ∃ ofs, a = .BA_addrstack ofs) := by
  unfold memcpy_small_arg at h
  split at h
  · cases h
    exact ⟨rs, .nil, offset_zero hv, .refl _ _, .inl ⟨rfl, .inl ⟨_, rfl, rfl⟩⟩⟩
  · rename_i ofs
    split at h
    · cases h
      exact ⟨rs, .nil, rfl, .refl _ _, .inl ⟨rfl, .inr rfl⟩⟩
    · cases h
      obtain ⟨t, run, val, keep⟩ := exec_addimm64 (rel := rel) (ge := ge) (.RR1 tmp) .XSP ofs (by simp [preg_of_iregsp]) rs m
      have e : t (.IR tmp) = argument rs (.BA_addrstack ofs) := val.trans (offset_long _ _ hv)
      exact ⟨t, run, (offset_zero (e.trans hv)).trans e, keep, .inr ⟨rfl, ofs, rfl⟩⟩
  · contradiction

theorem big_labels {a : BuiltinArg Preg} {tmp : Ireg} (h : memcpy_big_arg a tmp = .ok c) : NoLabel c := by
  unfold memcpy_big_arg at h
  split at h <;> cases h
  · intro x hx; simp at hx
  · exact .addimm64 _ _ _

theorem big_setup {a : BuiltinArg Preg} {tmp : Ireg} (h : memcpy_big_arg a tmp = .ok c) (rs : Regset) (m : Mem)
    {b' : Block} {o' : Ptrofs} (hv : argument rs a = .Vptr b' o') :
    ∃ t, Exec rel ge c rs m t m ∧ t (.IR tmp) = argument rs a ∧ Keeps [.IR tmp, .IR .X16] rs t := by
  unfold memcpy_big_arg at h
  split at h
  · rename_i r
    cases h
    refine ⟨write rs (.IR tmp) (rs (.IR r)), .one (fun _ => rfl) (fun h => by contradiction) ?_, ?_, (Keeps.write _ _ _).wider (by simp)⟩
    · simp [write, nextinstr, Asm.set]
    · simp [write, nextinstr, Asm.set, argument]
  · rename_i ofs
    cases h
    obtain ⟨t, run, val, keep⟩ := exec_addimm64 (rel := rel) (ge := ge) (.RR1 tmp) .XSP ofs (by simp [preg_of_iregsp]) rs m
    exact ⟨t, run, val.trans (offset_long _ _ hv), keep⟩
  · contradiction

/-- Both addresses of a small copy. -/
theorem small_addresses {sz : Int} {src dst : BuiltinArg Preg} (h : memcpySmall sz src dst = .ok c)
    (hs : argumentOk src = true) (hd : argumentOk dst = true) (rs : Regset) (m : Mem) {b₁ b₂ : Block} {o₁ o₂ : Ptrofs}
    (vs : argument rs src = .Vptr b₁ o₁) (vd : argument rs dst = .Vptr b₂ o₂) :
    ∃ pre bs os bd od t, c = pre ++ copySmall 8 bs os bd od sz ∧ Exec rel ge pre rs m t m ∧
      Val.offset_ptr (t (preg_of_iregsp bs)) os = .Vptr b₁ o₁ ∧ Val.offset_ptr (t (preg_of_iregsp bd)) od = .Vptr b₂ o₂ ∧
      sr bs ∉ smallTemps ∧ sr bd ∉ smallTemps ∧ Keeps [.IR .X15, .IR .X16, .IR .X17] rs t := by
  obtain ⟨tsrc, tdst, cs, bs, os, cd, bd, od, h₁, h₂, rfl, ts, td, free₁, free₂, two⟩ : ∃ tsrc tdst cs bs os cd bd od,
      memcpy_small_arg sz src tsrc = .ok (cs, bs, os) ∧ memcpy_small_arg sz dst tdst = .ok (cd, bd, od) ∧
      c = cs ++ cd ++ copySmall 8 bs os bd od sz ∧ (tsrc = .X15 ∨ tsrc = .X17) ∧ (tdst = .X15 ∨ tdst = .X17) ∧
      (∀ r, dst = .BA (.IR r) → r ≠ tsrc) ∧ (∀ r, src = .BA (.IR r) → r ≠ tdst) ∧
      (∀ o o', src = .BA_addrstack o → dst = .BA_addrstack o' → tsrc ≠ tdst) := by
    unfold memcpySmall at h
    dsimp only [Bind.bind, Pure.pure] at h
    generalize ht : (if dst = .BA (.IR .X17) then Ireg.X15 else .X17) = tsrc at h
    generalize ht' : (if src = .BA (.IR .X15) then Ireg.X17 else .X15) = tdst at h
    cases h₁ : memcpy_small_arg sz src tsrc with
    | error => rw [h₁] at h; contradiction
    | ok r₁ =>
      cases h₂ : memcpy_small_arg sz dst tdst with
      | error => rw [h₁, Res.bind, h₂] at h; contradiction
      | ok r₂ =>
        rw [h₁, Res.bind, h₂] at h
        cases h
        refine ⟨tsrc, tdst, _, _, _, _, _, _, h₁, h₂, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · subst ht; split <;> simp
        · subst ht'; split <;> simp
        · intro r hr e
          subst hr ht
          split at e
          · rename_i h'; subst e; simp at h'
          · rename_i h'; subst e; simp at h'
        · intro r hr e
          subst hr ht'
          split at e
          · rename_i h'; subst e; simp at h'
          · rename_i h'; subst e; simp at h'
        · intro o o' e e'
          subst e e' ht ht'
          simp
  have safe : ∀ {a : BuiltinArg Preg} {r}, argumentOk a = true → a = .BA (.IR r) → r ≠ .X16 ∧ r ≠ .X30 := by
    intro a r ok e
    subst e
    simpa [argumentOk] using ok
  have clear : ∀ {r : Ireg}, r ≠ .X16 ∧ r ≠ .X30 → sr (.RR1 r) ∉ smallTemps := by
    intro r h
    simp only [sr, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun e => h.1 (xr_inj e), fun e => h.2 (xr_inj e)⟩
  have temp : ∀ {r : Ireg}, r = .X15 ∨ r = .X17 → r ≠ .X16 ∧ r ≠ .X30 := by
    intro r h; rcases h with rfl | rfl <;> decide
  obtain ⟨t₁, run₁, val₁, keep₁, shape₁⟩ := small_setup (rel := rel) (ge := ge) h₁ rs m vs
  have same : argument t₁ dst = argument rs dst := by
    cases dst <;> try contradiction
    · rename_i r
      cases r <;> try contradiction
      rename_i r
      exact keep₁ _ (by simp) (by simp [free₁ r rfl, (safe hd rfl).1])
    · exact congrArg (Val.offset_ptr · _) (keep₁ .SP (by simp) (by simp))
  obtain ⟨t₂, run₂, val₂, keep₂, shape₂⟩ := small_setup (rel := rel) (ge := ge) h₂ t₁ m (same.trans vd)
  refine ⟨cs ++ cd, bs, os, bd, od, t₂, rfl, run₁.append run₂, ?_, ?_, ?_, ?_, ?_⟩
  · have : t₂ (preg_of_iregsp bs) = t₁ (preg_of_iregsp bs) := by
      rcases shape₂ with ⟨rfl, -⟩ | ⟨rfl, o', hdst⟩
      · rfl
      · refine keep₂ _ (base_not_pc _) ?_
        rcases shape₁ with ⟨-, ⟨r, hr, rfl⟩ | rfl⟩ | ⟨rfl, o, hsrc⟩
        · simp [preg_of_iregsp, free₂ r hr, (safe hs hr).1]
        · simp [preg_of_iregsp]
        · simp [preg_of_iregsp, two _ _ hsrc hdst, (temp ts).1]
    rw [this, val₁, vs]
  · rw [val₂, same, vd]
  · rcases shape₁ with ⟨-, ⟨r, hr, rfl⟩ | rfl⟩ | ⟨rfl, -⟩
    · exact clear (safe hs hr)
    · decide
    · exact clear (temp ts)
  · rcases shape₂ with ⟨-, ⟨r, hr, rfl⟩ | rfl⟩ | ⟨rfl, -⟩
    · exact clear (safe hd hr)
    · decide
    · exact clear (temp td)
  · refine Keeps.trans (keep₁.wider ?_) (keep₂.wider ?_)
    · rcases ts with rfl | rfl <;> simp
    · rcases td with rfl | rfl <;> simp

/-- Addresses and count of a large copy. -/
theorem big_addresses {sz : Int} {src dst : BuiltinArg Preg} {lbl : Label} (h : memcpyBig sz src dst lbl = .ok c)
    (hd : argumentOk dst = true) (rs : Regset) (m : Mem) {b₁ b₂ : Block} {o₁ o₂ : Ptrofs}
    (vs : argument rs src = .Vptr b₁ o₁) (vd : argument rs dst = .Vptr b₂ o₂) :
    ∃ pre t, c = pre ++ (copyLoop lbl ++ copyTail sz) ∧ Exec rel ge pre rs m t m ∧ t (.IR .X30) = .Vptr b₁ o₁ ∧
      t (.IR .X14) = .Vptr b₂ o₂ ∧ t (.IR .X15) = .Vint (I32.repr (sz / 16)) ∧
      Keeps [.IR .X14, .IR .X15, .IR .X16, .IR .X30] rs t ∧ NoLabel pre := by
  unfold memcpyBig at h
  dsimp only [Bind.bind, Pure.pure] at h
  cases h₁ : memcpy_big_arg src .X30 with
  | error => rw [h₁] at h; contradiction
  | ok cs =>
    cases h₂ : memcpy_big_arg dst .X14 with
    | error => rw [h₁, Res.bind, h₂] at h; contradiction
    | ok cd =>
      rw [h₁, Res.bind, h₂] at h
      cases h
      obtain ⟨t₁, run₁, val₁, keep₁⟩ := big_setup (rel := rel) (ge := ge) h₁ rs m vs
      have same : argument t₁ dst = argument rs dst := by
        cases dst <;> try contradiction
        · rename_i r
          cases r <;> try contradiction
          rename_i r
          have ok : r ≠ .X16 ∧ r ≠ .X30 := by simpa [argumentOk] using hd
          exact keep₁ _ (by simp) (by simp [ok])
        · exact congrArg (Val.offset_ptr · _) (keep₁ .SP (by simp) (by simp))
      obtain ⟨t₂, run₂, val₂, keep₂⟩ := big_setup (rel := rel) (ge := ge) h₂ t₁ m (same.trans vd)
      obtain ⟨t₃, run₃, eff⟩ := loadimm32_correct .X15 (I32.repr (sz / 16)) [] t₂
      obtain ⟨p, e, run₃⟩ := exec_moves (rel := rel) (ge := ge) run₃ m
      rw [List.append_nil] at e
      subst e
      refine ⟨cs ++ cd ++ loadimm32 .X15 (I32.repr (sz / 16)) [], t₃, by simp only [List.append_assoc],
        (run₁.append run₂).append run₃, ?_, ?_, eff.result, ?_, ((big_labels h₁).append (big_labels h₂)).append (.loadimm32 _ _)⟩
      · rw [eff.preserved _ (by simp) (by simp), keep₂ _ (by simp) (by simp), val₁, vs]
      · rw [eff.preserved _ (by simp) (by simp), val₂, same, vd]
      · refine Keeps.trans ((keep₁.wider (by simp)).trans (keep₂.wider (by simp))) fun r hr hl => eff.preserved r hr ?_
        rintro rfl
        simp at hl

end LCC.AArch64.Machine
