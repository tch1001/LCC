/-
  A whole `__builtin_memcpy_aligned` on the machine: address computation and
  copying sequence together do what the external semantics of the builtin says.
-/
import LCC.AArch64.Machine.CopySetup

namespace LCC.AArch64.Machine
open Asm Asmgen Smallstep Expand

variable {A : Place} {fixed : Address → Prop} {img : Image} {lib : Library} {ge : Genv} {rel : Relocation}
  {rs rs' t : Regset} {m m' : Mem} {s s' : MState} {f : Function} {b : Block} {o : Ptrofs} {c : Code}

/-! ## The carry flag -/

theorem needsCarry_skip {a b : Code} (h : ∀ i ∈ a, setsFlags i = false) (hb : needsCarry b = true) : needsCarry (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons i a ih =>
    rw [List.cons_append, needsCarry, h i (by simp), ih fun i hi => h i (by simp [hi])]
    simp

theorem copySmall_flags (fuel : Nat) (bs bd : Iregsp) : ∀ (os od : Ptrofs) (sz : Int), ∀ i ∈ copySmall fuel bs os bd od sz,
    setsFlags i = false := by
  induction fuel with
  | zero => intro os od sz i hi; simp [copySmall] at hi
  | succ fuel ih =>
    intro os od sz i hi
    simp only [copySmall] at hi
    repeat' split at hi
    all_goals first
      | (simp at hi; done)
      | (simp only [List.cons_append, List.nil_append, List.mem_cons] at hi
         rcases hi with rfl | rfl | hi <;> first | rfl | exact ih _ _ _ _ hi)

theorem copyBig_flags (lbl : Label) (sz : Int) : ∀ i ∈ copyLoop lbl ++ copyTail sz, setsFlags i = false := by
  intro i hi
  simp only [copyLoop, copyTail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl | rfl | rfl | rfl) | (((hi | hi) | hi) | hi) <;> first
    | rfl
    | (split at hi
       · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
         rcases hi with rfl | rfl <;> rfl
       · simp at hi)

/-! ## After the copy -/

/-- Registers whose contents are lost in a copy. -/
abbrev copyTemps : List Ireg := [.X14, .X15, .X16, .X17, .X30]

theorem Copying.regs {T : List Reg} {src dst : Address} {k : Nat} (h : Copying T s s' src dst k) (st : Regs A t s)
    (sub : ∀ r, xr r ∈ T → r ∈ copyTemps) (temps : ∀ r ∈ copyTemps, rs' (.IR r) = .Vundef)
    (other : ∀ r, r ≠ .PC → (∀ i ∈ copyTemps, r ≠ .IR i) → rs' r = t r) : Regs A rs' s' := by
  refine ⟨fun r => ?_, fun r => ?_, ?_, ?_⟩
  · by_cases hr : r ∈ copyTemps
    · rw [temps r hr]; trivial
    · rw [other _ (by simp) (by intro i hi e; exact hr (by cases e; exact hi)), h.x _ fun hx => hr (sub r hx)]
      exact st.x r
  · rw [other _ (by simp) (by simp), h.d]
    exact st.d r
  · rw [other _ (by simp) (by simp), h.sp]
    exact st.sp
  · have := st.flags
    rw [h.flags]
    constructor <;> rw [other _ (by simp) (by simp)]
    · exact this.n
    · exact this.z
    · exact this.v

/-- Where a copy starts, once its addresses are in registers. -/
structure Ready (A : Place) (fixed : Address → Prop) (img : Image) (lib : Library) (ge : Genv) (f : Function) (b : Block)
    (o : Ptrofs) (base : Address) (t : Regset) (m : Mem) (s : MState) : Prop where
  start : Start A fixed t m s
  world : World A fixed img lib.entry ge s.mem
  pc : PcRel A ge t s
  stack : ∀ b o a, t .SP = .Vptr b o → A b = some a → a.toNat % 16 = 0
  func : LCC.Genv.find_funct_ptr ge b = some (.Internal f)
  counter : t .PC = .Vptr b o
  place : A b = some base
  placed : Placed fixed img lib.entry s.mem f base
  at_ : At fixed s.mem f base o.toNat s

theorem Matches.ready (h : Matches fixed img lib ge (.State t m) s) (pc : t .PC = .Vptr b o)
    (hf : LCC.Genv.find_funct_ptr ge b = some (.Internal f)) : ∃ A base, Ready A fixed img lib ge f b o base t m s := by
  cases h with
  | @intro A _ _ _ st world rel stack =>
    obtain ⟨base, hb, next, -⟩ := rel.internal b o f pc hf
    obtain ⟨base', hb', placed⟩ := world.internal b f hf
    cases hb.symm.trans hb'
    exact ⟨A, base, st, world, rel, stack, hf, pc, hb, placed, ⟨next, fun _ _ => rfl⟩⟩

theorem Ready.finish {base : Address} (h : Ready A fixed img lib ge f b o base t m s) {T : List Reg} {src dst : Address} {n : Nat}
    (cp : Copying T s s' src dst n) (ranges : Ranges fixed src dst n) (mem : MemRel A m' (copied s.mem src dst n))
    (lay : Layout A fixed m') (seg : Segment f o.toNat c) (flags : ∀ i ∈ c, setsFlags i = false)
    (at' : At fixed s.mem f base (o.toNat + c.length) s') (sub : ∀ r, xr r ∈ T → r ∈ copyTemps)
    (temps : ∀ r ∈ copyTemps, rs' (.IR r) = .Vundef)
    (other : ∀ r, r ≠ .PC → (∀ i ∈ copyTemps, r ≠ .IR i) → rs' r = t r) {o' : Ptrofs}
    (pc : rs' .PC = .Vptr b o') (ho : o'.toNat = o.toNat + c.length) : Matches fixed img lib ge (.State rs' m') s' := by
  have same : ∀ x, fixed x → s'.mem x = s.mem x := fun x hx => by rw [cp.mem]; exact ranges.keeps (Nat.le_refl _) _ x hx
  refine .intro ⟨cp.regs h.start.regs sub temps other, cp.mem ▸ mem, lay⟩ (h.world.congr same) ⟨?_, ?_, ?_⟩ ?_
  · intro b₁ o₁ f₁ hp hf
    cases pc.symm.trans hp
    cases h.func.symm.trans hf
    refine ⟨base, h.place, by rw [ho]; exact at'.pc, fun hc => ?_⟩
    obtain ⟨_, _, _, carry⟩ := h.pc.internal b o f h.counter h.func
    rw [other _ (by simp) (by simp), cp.flags]
    refine carry ?_
    obtain ⟨rest, e⟩ := seg
    rw [ho, ← List.drop_drop, ← e, List.drop_left] at hc
    rw [← e]
    exact needsCarry_skip flags hc
  · intro b₁ ef hp hf
    obtain ⟨rfl, -⟩ := Val.Vptr.inj (pc.symm.trans hp)
    cases h.func.symm.trans hf
  · intro hp
    cases pc.symm.trans hp
  · intro b₁ o₁ a hs ha
    rw [other _ (by simp) (by simp)] at hs
    exact h.stack _ _ _ hs ha

theorem Rep.address {v : Val} {w : BitVec 64} {o o' : Ptrofs} {b : Block} (h : Rep A v w) (e : Val.offset_ptr v o = .Vptr b o') :
    ∃ a, A b = some a ∧ w + o = a + o' := by
  cases v <;> simp only [Val.offset_ptr] at e <;> try contradiction
  cases e
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨a, ha, ?_⟩
  rw [BitVec.add_assoc]
  rfl

theorem ofInt_natCast' (n : Nat) : BitVec.ofInt 32 (n : Int) = BitVec.ofNat 32 n := BitVec.ofInt_natCast 32 n

/-! ## The builtin -/

/-- The first label of a code sequence, with the number of instructions before it. -/
def firstLabel : Code → Option (Label × Nat)
  | [] => none
  | .Plabel l :: _ => some (l, 0)
  | _ :: c => (firstLabel c).map fun (l, n) => (l, n + 1)

theorem firstLabel_append {pre c : Code} {l : Label} (h : NoLabel pre) : firstLabel (pre ++ .Plabel l :: c) = some (l, pre.length) := by
  induction pre with
  | nil => rfl
  | cons i pre ih =>
    have ih := ih fun x hx => h x (by simp [hx])
    have hi := fun x => h x
    simp only [List.mem_cons, not_or] at hi
    rw [List.cons_append]
    unfold firstLabel
    split
    · contradiction
    · rename_i e; cases e; exact absurd rfl (hi _).1
    · rename_i e; cases e; rw [ih]; rfl

/-- Conditions under which the copying sequence after position `pos` is
    correct: the arguments are not in registers that it uses, the count of its
    loop fits a word register, and its label leads to the loop. -/
def copyOk (c : Code) (pos : Nat) (sz : Int) (args : List (BuiltinArg Preg)) : Bool :=
  args.all argumentOk && (decide (sz < 64) || decide (sz < 2 ^ 36) &&
    match firstLabel (c.drop (pos + 1)) with
    | some (lbl, k) => labelOffset lbl c == some (Expand.bytes (c.take (pos + 1 + k)))
    | none => false)

/-- The expansion of the builtin. -/
def copyBody (sz : Int) (src dst : BuiltinArg Preg) (lbl : Label) : Res Code :=
  if sz < 64 then memcpySmall sz src dst else memcpyBig sz src dst lbl

theorem copy_step {sz al : Int} {src dst : BuiltinArg Preg} {lbl : Label} {ge' : Senv.T} {vargs : List Val} {v : Val} {tr : Trace}
    {body : Code} {o' : Ptrofs} (h : Matches fixed img lib ge (.State rs m) s) (hpc : rs .PC = .Vptr b o)
    (hf : LCC.Genv.find_funct_ptr ge b = some (.Internal f))
    (hinstr : find_instr (POfs.unsigned o) f.fn_code = some (.Pbuiltin (.EF_memcpy sz al) [dst, src] .BR_none))
    (hbody : copyBody sz src dst lbl = .ok body) (seg : Segment f (o.toNat + 1) body)
    (ok : copyOk f.fn_code o.toNat sz [dst, src] = true) (sp : Expanded.Aligned (rs .SP))
    (hargs : EvalBuiltinArgs ge' rs (rs .SP) m [dst, src] vargs) (hext : ExtcallMemcpySem sz al ge' vargs m tr v m')
    (pc : rs' .PC = .Vptr b o') (ho : o'.toNat = o.toNat + 1 + body.length)
    (temps : ∀ r ∈ copyTemps, rs' (.IR r) = .Vundef)
    (other : ∀ r, r ≠ .PC → (∀ i ∈ copyTemps, r ≠ .IR i) → rs' r = rs r) :
    tr = E0 ∧ ∃ s', Star Step lib s E0 s' ∧ Matches fixed img lib ge (.State rs' m') s' := by
  cases hext with
  | intro bd od bs os _ bytes _ hal hsz _ _ _ sep hl hs =>
  refine ⟨rfl, ?_⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hsz
  simp only [copyOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok
  obtain ⟨⟨okd, oks⟩, size⟩ := ok
  cases hargs with
  | cons hd hargs =>
  cases hargs with
  | cons hsrc hargs =>
  have vd := (argument_eval okd hd).symm
  have vs := (argument_eval oks hsrc).symm
  -- The builtin itself has no code.
  obtain ⟨A, base, st, here, stack⟩ := internal_step h hpc hf hinstr
  have next : nextinstr rs .PC = Val.offset_ptr (rs .PC) POfs.one := by simp [nextinstr, Asm.set]
  have succ := succ_toNat (checkCode_some here.placed.check).1 here.lt
  have h₀ : Matches fixed img lib ge (.State (nextinstr rs) m) s :=
    .intro ⟨st.regs.nextinstr, st.mem, st.layout⟩ here.world
      (here.step next (by simp [Expand.byteSize]) fun _ h =>
        (by simpa [setsFlags] using h : Bit (rs (.CR .CC)) s.flags.c)) stack
  rw [hpc] at next
  rw [← succ] at seg ho
  have sp₀ : ∀ a, argumentOk a = true → argument (nextinstr rs) a = argument rs a := by
    intro a ha
    cases a <;> try rfl
    rename_i r
    cases r <;> first | rfl | contradiction
  unfold copyBody at hbody
  split at hbody
  · -- Less than 64 bytes.
    rename_i lt
    obtain ⟨pre, b₁, o₁, b₂, o₂, t, rfl, run, a₁, a₂, free₁, free₂, keep⟩ := small_addresses (rel := img.relocation) (ge := ge)
      hbody oks okd (nextinstr rs) m ((sp₀ _ oks).trans vs) ((sp₀ _ okd).trans vd)
    obtain ⟨s₁, o'', run₁, h₁, pc₁, e₁⟩ := Exec.runs run h₀ next hf seg.left
    obtain ⟨A, base, ready⟩ := h₁.ready pc₁ hf
    have seg₁ := seg.right
    rw [← e₁] at seg₁
    obtain ⟨src, hsa, es⟩ := (ready.start.regs.irsp b₁).address a₁
    obtain ⟨dst, hda, ed⟩ := (ready.start.regs.irsp b₂).address a₂
    obtain ⟨ranges, mem, lay⟩ := ready.start.mem.copy ready.start.layout sep hl hs hsa hda
    have spt : t .SP = rs .SP := keep .SP (by simp) (by simp)
    have al₁ := stack_aligned ready.start ready.stack (spt ▸ sp)
    obtain ⟨s₂, run₂, at₂, cp⟩ := copySmall_runs (s₀ := s₁) ready.placed ranges 8 (k := 0)
      ((chunks_bound n (by omega))) (by omega) seg₁ ready.at_
      ⟨by rw [es]; simp, free₁, fun _ => al₁⟩ ⟨by rw [ed]; simp, free₂, fun _ => al₁⟩
      ⟨copied_zero.symm, fun _ _ => rfl, rfl, rfl, rfl⟩
    rw [Nat.zero_add] at cp
    refine ⟨s₂, star_trans Step run₁ run₂ rfl, ready.finish cp ranges mem lay seg₁ (copySmall_flags _ _ _ _ _ _) at₂ ?_ temps ?_ pc ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hr | hr <;> rw [xr_inj hr] <;> decide
    · intro r hr hi
      rw [other r hr hi, keep r hr ?_]
      · exact (if_neg hr).symm
      · simp [hi]
    · rw [ho, e₁, List.length_append, Nat.add_assoc]
  · rename_i ge64
    have big : (n : Int) < 2 ^ 36 ∧ (match firstLabel (f.fn_code.drop (o.toNat + 1)) with
        | some (lbl, k) => labelOffset lbl f.fn_code == some (Expand.bytes (f.fn_code.take (o.toNat + 1 + k)))
        | none => false) = true := by
      simpa [ge64] using size
    obtain ⟨small, label⟩ := big
    obtain ⟨pre, t, rfl, run, a₁, a₂, count, keep, plain⟩ := big_addresses (rel := img.relocation) (ge := ge)
      hbody okd (nextinstr rs) m ((sp₀ _ oks).trans vs) ((sp₀ _ okd).trans vd)
    obtain ⟨s₁, o'', run₁, h₁, pc₁, e₁⟩ := Exec.runs run h₀ next hf seg.left
    obtain ⟨A, base, ready⟩ := h₁.ready pc₁ hf
    have seg₁ := seg.right
    rw [← e₁] at seg₁
    obtain ⟨src, hsa, es⟩ := (show Rep A (.Vptr bs os) (s₁.x (xr .X30)) from a₁ ▸ ready.start.regs.x .X30)
    obtain ⟨dst, hda, ed⟩ := (show Rep A (.Vptr bd od) (s₁.x (xr .X14)) from a₂ ▸ ready.start.regs.x .X14)
    have hc : (s₁.x (xr .X15)).setWidth 32 = I32.repr ((n : Int) / 16) :=
      (show Rep A (.Vint _) (s₁.x (xr .X15)) from count ▸ ready.start.regs.x .X15)
    obtain ⟨ranges, mem, lay⟩ := ready.start.mem.copy ready.start.layout sep hl hs hsa hda
    obtain ⟨q, hq⟩ : ∃ q, n / 16 = q + 1 := ⟨n / 16 - 1, by omega⟩
    have loop : labelOffset lbl f.fn_code = some (Expand.bytes (f.fn_code.take o''.toNat)) := by
      obtain ⟨rest, e⟩ := seg
      rw [← succ, ← e] at label
      simp only [copyLoop, List.append_assoc, List.cons_append] at label
      rw [firstLabel_append plain] at label
      rw [e₁]
      exact eq_of_beq label
    obtain ⟨s₂, run₂, at₂, mv⟩ := copyLoop_runs (s₀ := s₁) ready.placed ranges (k := 0) loop seg₁.left q (by omega)
      (by simp only [Int.toNat_natCast]; omega) ready.at_
      ⟨⟨copied_zero.symm, fun _ _ => rfl, rfl, rfl, rfl⟩, by rw [es]; simp, by rw [ed]; simp⟩
      (by rw [hc, ← hq, show ((n : Int) / 16) = ((n / 16 : Nat) : Int) by omega]; exact ofInt_natCast' _)
    obtain ⟨s₃, run₃, at₃, mv⟩ := copyTail_runs ready.placed ranges seg₁.right at₂ mv (by simp only [Int.toNat_natCast]; omega)
    have cp := mv.copy
    rw [show 0 + 16 * (q + 1) + n % 16 = (n : Int).toNat by simp only [Int.toNat_natCast]; omega] at cp
    refine ⟨s₃, star_trans Step run₁ (star_trans Step run₂ run₃ rfl) rfl, ready.finish cp ranges mem lay seg₁ (copyBig_flags _ _)
      (by rw [List.length_append, ← Nat.add_assoc]; exact at₃) ?_ temps ?_ pc ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hr | hr | hr | hr | hr <;> rw [xr_inj hr] <;> decide
    · intro r hr hi
      rw [other r hr hi, keep r hr ?_]
      · exact (if_neg hr).symm
      · simp [hi]
    · rw [ho, e₁, List.length_append, Nat.add_assoc]

end LCC.AArch64.Machine
