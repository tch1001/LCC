/-
  A program in machine memory, and the correspondence of program counters.
-/
import LCC.AArch64.Machine.Position

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {zones : Zones} {rs rs' : Regset} {m m' : Mem} {s s' : MState}
  {l : List Inst} {rel : Relocation} {ge : Genv} {f : Function} {i : Instruction} {v : Val} {w : BitVec 64}
  {b : Block} {o : Ptrofs} {base : Address}

/-- Addresses chosen by the linker. -/
structure Image where
  address : Ident → Option Address
  literal : Bool → BitVec 64 → Option Address
  /-- The code of a library function, if it is loaded with the program. -/
  stub : ExternalFunction → List Word := fun _ => []

namespace Image

def env (img : Image) (f : Function) (base : Address) : Env := ⟨f.fn_code, base, img.address, img.literal⟩

/-- Symbol addresses split as ADRP and the low twelve bits do. -/
def relocation (img : Image) : Relocation :=
  .ofLow fun _ id ofs => low12 ((img.address id).getD 0 + ofs)

end Image

/-- Registers that hold an argument are not used by the copy. -/
def argumentOk : BuiltinArg Preg → Bool
  | .BA (.IR r) => r != .X16 && r != .X30
  | .BA_addrstack _ => true
  | _ => false

/-- The first label of a code sequence, with the number of instructions before it. -/
def firstLabel : Code → Option (Label × Nat)
  | [] => none
  | .Plabel l :: _ => some (l, 0)
  | _ :: c => (firstLabel c).map fun (l, n) => (l, n + 1)

/-- The loop of a large copy after position `pos` jumps to its own label. -/
def loopOk (c : Code) (pos : Nat) : Bool :=
  match firstLabel (c.drop (pos + 1)) with
  | some (lbl, k) => labelOffset lbl c == some (Expand.bytes (c.take (pos + 1 + k)))
  | none => false

theorem loopOk_label {c : Code} {pos k : Nat} {lbl : Label} (h : loopOk c pos = true)
    (first : firstLabel (c.drop (pos + 1)) = some (lbl, k)) : labelOffset lbl c = some (Expand.bytes (c.take (pos + 1 + k))) := by
  rw [loopOk, first] at h
  exact eq_of_beq h

/-- Conditions under which the copying sequence after position `pos` is
    correct: the arguments are not in registers that it uses, the count of its
    loop fits a word register, and its label leads to the loop. -/
def copyOk (c : Code) (pos : Nat) (sz : Int) (args : List (BuiltinArg Preg)) : Bool :=
  args.all argumentOk && (decide (sz < 64) || decide (sz < 2 ^ 36) && loopOk c pos)

/-- The block copies in the code after position `pos` of `c`. -/
def copiesOk (c : Code) : Nat → Code → Bool
  | _, [] => true
  | pos, i :: k =>
    (match i with
      | .Pbuiltin (.EF_memcpy sz _) args _ => copyOk c pos sz args
      | _ => true) && copiesOk c (pos + 1) k

theorem copiesOk_at {c k : Code} {pos : Nat} (h : copiesOk c pos k = true) {n : Nat} {sz al : Int}
    {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg} (hn : k[n]? = some (.Pbuiltin (.EF_memcpy sz al) args res)) :
    copyOk c (pos + n) sz args = true := by
  induction k generalizing pos n with
  | nil => simp at hn
  | cons i k ih =>
    simp only [copiesOk, Bool.and_eq_true] at h
    cases n with
    | zero => cases hn; exact h.1
    | succ n =>
      have := ih h.2 (by simpa using hn)
      rwa [Nat.add_assoc, Nat.add_comm 1] at this

/-- The static conditions on a function under which the proof applies. -/
def checkCode (c : Code) : Bool :=
  decide (Expand.bytes c < 2 ^ 64) && decide (c.length < 2 ^ 64) && carryOk c && !needsCarry c && c.all keepsStack &&
    copiesOk c 0 c

structure Placed (zones : Zones) (img : Image) (library : Address → Option ExternalFunction)
    (mem : Memory) (f : Function) (base : Address) : Prop where
  aligned : base.toNat % 4 = 0
  check : checkCode f.fn_code = true
  code : ∃ out, lowerCode (img.env f base) base f.fn_code = some out ∧ Holds mem base out
  fixed : ∀ k, k < Expand.bytes f.fn_code → zones.fixed (base + BitVec.ofNat 64 k)
  runs : ∀ k, k < Expand.bytes f.fn_code → zones.executable (base + BitVec.ofNat 64 k)
  inside : ∀ k, k < Expand.bytes f.fn_code → base + BitVec.ofNat 64 k ≠ 0 ∧ library (base + BitVec.ofNat 64 k) = none

/-- The words `l` are at address `a`. -/
structure Stub (zones : Zones) (mem : Memory) (a : Address) (l : List Word) : Prop where
  word : ∀ k x, l[k]? = some x → BitVec.ofNat 32 (readBytes mem (a + BitVec.ofNat 64 (4 * k)) 4) = x
  place : ∀ k, k < l.length → (a + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 ∧ a + BitVec.ofNat 64 (4 * k) ≠ 0
  fixed : ∀ k, k < 4 * l.length → zones.fixed (a + BitVec.ofNat 64 k)
  runs : ∀ k, k < 4 * l.length → zones.executable (a + BitVec.ofNat 64 k)

def volatileAccess : Instruction → Bool
  | .Pbuiltin (.EF_vload _) _ _ | .Pbuiltin (.EF_vstore _) _ _ => true
  | _ => false

/-- The program is loaded at the places given by `A`. -/
structure World (A : Place) (zones : Zones) (img : Image) (library : Address → Option ExternalFunction)
    (ge : Genv) (mem : Memory) : Prop where
  symbol : ∀ id b a, LCC.Genv.find_symbol ge id = some b → img.address id = some a → A b = some a
  internal : ∀ b f, LCC.Genv.find_funct_ptr ge b = some (.Internal f) →
    ∃ base, A b = some base ∧ Placed zones img library mem f base
  external : ∀ b ef, LCC.Genv.find_funct_ptr ge b = some (.External ef) →
    ∃ a, A b = some a ∧ a ≠ 0 ∧ library a = some ef ∧ Stub zones mem a (img.stub ef)
  literal : ∀ dbl bits a, img.literal dbl bits = some a →
    BitVec.ofNat 64 (readBytes mem a (if dbl then 8 else 4)) = bits ∧
      ∀ k, k < (if dbl then 8 else 4) → zones.fixed (a + BitVec.ofNat 64 k) ∧ zones.readable (a + BitVec.ofNat 64 k)
  /-- CompCert takes an access to a volatile variable for an event, with a value
      that the surroundings choose. The machine has only memory, so a program
      with volatile accesses may not have such variables. -/
  devices : ∀ b f, LCC.Genv.find_funct_ptr ge b = some (.Internal f) → f.fn_code.any volatileAccess = true →
    ∀ b', LCC.Genv.block_is_volatile ge b' = false

variable {img : Image} {library : Address → Option ExternalFunction} {mem mem' : Memory}

theorem Placed.congr (h : Placed zones img library mem f base) (hm : ∀ x, zones.fixed x → mem' x = mem x) :
    Placed zones img library mem' f base := by
  obtain ⟨out, hl, hh⟩ := h.code
  refine ⟨h.aligned, h.check, ⟨out, hl, fun k x hx => ?_⟩, h.fixed, h.runs, h.inside⟩
  rw [readBytes_congr, hh k x hx]
  intro j hj
  apply hm
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply h.fixed
  have := (List.getElem?_eq_some_iff.mp hx).1
  have := lowerCode_length hl
  omega

theorem Stub.congr {a : Address} {l : List Word} (h : Stub zones mem a l) (hm : ∀ x, zones.fixed x → mem' x = mem x) :
    Stub zones mem' a l := by
  refine ⟨fun k x hx => ?_, h.place, h.fixed, h.runs⟩
  have := (List.getElem?_eq_some_iff.mp hx).1
  rw [readBytes_congr, h.word k x hx]
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hm _ (h.fixed _ (by omega))

theorem World.congr (h : World A zones img library ge mem) (hm : ∀ x, zones.fixed x → mem' x = mem x) :
    World A zones img library ge mem' := by
  refine ⟨h.symbol, fun b f hf => ?_, fun b ef hf => ?_, fun dbl bits a ha => ?_, h.devices⟩
  · obtain ⟨base, hb, hp⟩ := h.internal b f hf
    exact ⟨base, hb, hp.congr hm⟩
  · obtain ⟨a, ha, nz, own, code⟩ := h.external b ef hf
    exact ⟨a, ha, nz, own, code.congr hm⟩
  · obtain ⟨hr, hx⟩ := h.literal dbl bits a ha
    exact ⟨by rw [readBytes_congr fun k hk => hm _ (hx k hk).1]; exact hr, hx⟩

/-- The same program under other rights. -/
theorem World.rights {zones' : Zones} (h : World A zones img library ge mem) (fixed : ∀ x, zones.fixed x → zones'.fixed x)
    (readable : ∀ x, zones.readable x → zones'.readable x) (executable : ∀ x, zones.executable x → zones'.executable x) :
    World A zones' img library ge mem := by
  refine ⟨h.symbol, fun b f hf => ?_, fun b ef hf => ?_, fun dbl bits a ha => ?_, h.devices⟩
  · obtain ⟨base, hb, hp⟩ := h.internal b f hf
    exact ⟨base, hb, hp.aligned, hp.check, hp.code, fun k hk => fixed _ (hp.fixed k hk),
      fun k hk => executable _ (hp.runs k hk), hp.inside⟩
  · obtain ⟨a, ha, nz, own, code⟩ := h.external b ef hf
    exact ⟨a, ha, nz, own, code.word, code.place, fun k hk => fixed _ (code.fixed k hk), fun k hk => executable _ (code.runs k hk)⟩
  · obtain ⟨hr, hx⟩ := h.literal dbl bits a ha
    exact ⟨hr, fun k hk => ⟨fixed _ (hx k hk).1, readable _ (hx k hk).2⟩⟩

theorem World.linked (h : World A zones img library ge mem) (f : Function) (base : Address) :
    Linked A img.relocation ge (img.env f base) := by
  have sym : ∀ id ofs a, (img.env f base).symbolAt id ofs = some a → ∃ x, img.address id = some x ∧ a = x + ofs := by
    intro id ofs a ha
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨x, hx, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;> intro id ofs a ha <;> obtain ⟨x, hx, rfl⟩ := sym id ofs a ha
  · unfold LCC.Genv.symbol_address
    split
    · exact ⟨x, h.symbol _ _ _ (by assumption) hx, rfl⟩
    · trivial
  · simp only [Image.relocation, Relocation.ofLow, hx, Option.getD_some]
    exact .long _
  · simp only [Image.relocation, Relocation.ofLow, hx, Option.getD_some]
    unfold LCC.Genv.symbol_address
    split
    · refine ⟨x, h.symbol _ _ _ (by assumption) hx, ?_⟩
      simp only [POfs.sub, POfs.of_int64, POfs.repr, I64.repr_unsigned, I64.sub]
      have := page_low (x + ofs)
      generalize low12 (x + ofs) = q at *
      generalize page (x + ofs) = p at *
      bv_omega
    · trivial

theorem World.mono {A' : Place} (h : World A zones img library ge mem) (sub : ∀ b a, A b = some a → A' b = some a) :
    World A' zones img library ge mem := by
  refine ⟨fun id b a hs ha => sub _ _ (h.symbol id b a hs ha), fun b f hf => ?_, fun b ef hf => ?_, h.literal, h.devices⟩
  · obtain ⟨base, hb, hp⟩ := h.internal b f hf
    exact ⟨base, sub _ _ hb, hp⟩
  · obtain ⟨a, ha, ho⟩ := h.external b ef hf
    exact ⟨a, sub _ _ ha, ho⟩

/-! ## Program counters -/

structure PcRel (A : Place) (ge : Genv) (rs : Regset) (s : MState) : Prop where
  internal : ∀ b o f, rs .PC = .Vptr b o → LCC.Genv.find_funct_ptr ge b = some (.Internal f) → ∃ base, A b = some base ∧
    s.pc = base + BitVec.ofNat 64 (Expand.bytes (f.fn_code.take o.toNat)) ∧
    (needsCarry (f.fn_code.drop o.toNat) = true → Bit (rs (.CR .CC)) s.flags.c)
  external : ∀ b ef, rs .PC = .Vptr b POfs.zero → LCC.Genv.find_funct_ptr ge b = some (.External ef) → A b = some s.pc
  null : rs .PC = Vnullptr → s.pc = 0

/-- Control at instruction `i` of the function `f` in block `b`. -/
structure Here (A : Place) (zones : Zones) (img : Image) (library : Address → Option ExternalFunction)
    (ge : Genv) (f : Function) (b : Block) (o : Ptrofs) (base : Address) (i : Instruction) (rs : Regset) (s : MState) : Prop where
  world : World A zones img library ge s.mem
  pc : rs .PC = .Vptr b o
  func : LCC.Genv.find_funct_ptr ge b = some (.Internal f)
  instr : find_instr (POfs.unsigned o) f.fn_code = some i
  place : A b = some base
  placed : Placed zones img library s.mem f base
  next : s.pc = base + BitVec.ofNat 64 (Expand.bytes (f.fn_code.take o.toNat))
  carry : needsCarry (f.fn_code.drop o.toNat) = true → Bit (rs (.CR .CC)) s.flags.c

theorem checkCode_some {c : Code} (h : checkCode c = true) :
    c.length < 2 ^ 64 ∧ carryOk c = true ∧ needsCarry c = false ∧ ∀ i ∈ c, keepsStack i = true := by
  simp only [checkCode, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩

theorem checkCode_copies {c : Code} (h : checkCode c = true) : copiesOk c 0 c = true := by
  simp only [checkCode, Bool.and_eq_true] at h
  exact h.2

theorem checkCode_bytes {c : Code} (h : checkCode c = true) : Expand.bytes c < 2 ^ 64 := by
  simp only [checkCode, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1

theorem unsigned_toNat (o : Ptrofs) : (POfs.unsigned o).toNat = o.toNat := by
  simp [POfs.unsigned, I64.unsigned]

theorem bytes_take_succ {c pre : Code} {n : Nat} (h₁ : c.take n = pre) (h₃ : c.take (n + 1) = pre ++ [i]) :
    BitVec.ofNat 64 (Expand.bytes (c.take (n + 1))) =
      BitVec.ofNat 64 (Expand.bytes (c.take n)) + BitVec.ofNat 64 (Expand.byteSize i) := by
  rw [h₁, h₃, Expanded.bytes_append]
  simp only [Expand.bytes, Nat.add_zero, BitVec.ofNat_add]

theorem succ_toNat {c : Code} (hc : c.length < 2 ^ 64) (h : o.toNat < c.length) :
    (POfs.add o POfs.one).toNat = o.toNat + 1 := by
  change (o + 1#64).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Here.lt (h : Here A zones img library ge f b o base i rs s) : o.toNat < f.fn_code.length := by
  obtain ⟨pre, suf, e, hn, -⟩ := find_split h.instr
  rw [e, List.length_append, List.length_cons]
  have := unsigned_toNat o
  omega

/-- Control passes to the next instruction. -/
theorem Here.step (h : Here A zones img library ge f b o base i rs s) (hpc : rs' .PC = Val.offset_ptr (rs .PC) POfs.one)
    (hs : s'.pc = s.pc + BitVec.ofNat 64 (Expand.byteSize i))
    (hc : testsBits i = false → (setsFlags i = true ∨ Bit (rs (.CR .CC)) s.flags.c) → Bit (rs' (.CR .CC)) s'.flags.c) :
    PcRel A ge rs' s' := by
  obtain ⟨pre, suf, e, hn, h₁, h₂, h₃, h₄⟩ := find_split h.instr
  obtain ⟨len, carry, -, -⟩ := checkCode_some h.placed.check
  rw [unsigned_toNat] at h₁ h₂ h₃ h₄
  rw [h.pc] at hpc
  have succ := succ_toNat len h.lt
  refine ⟨?_, ?_, ?_⟩
  · intro b' o' f' hpc' hf'
    cases hpc.symm.trans hpc'
    cases h.func.symm.trans hf'
    refine ⟨base, h.place, ?_, ?_⟩
    · rw [succ, bytes_take_succ h₁ h₃, ← BitVec.add_assoc, ← h.next, hs]
    · intro hn
      rw [succ, h₄] at hn
      have lose : losesCarry i = false := by
        cases hl : losesCarry i with
        | false => rfl
        | true =>
          rw [e] at carry
          rw [carryOk_at carry hl] at hn
          contradiction
      simp only [losesCarry, Bool.or_eq_false_iff] at lose
      refine hc lose.1.1 ?_
      cases hs : setsFlags i with
      | true => exact .inl rfl
      | false =>
        refine .inr (h.carry ?_)
        rw [h₂, needsCarry, hs, hn]
        simp
  · intro b' ef hpc' hf'
    obtain ⟨rfl, -⟩ := Val.Vptr.inj (hpc.symm.trans hpc')
    cases h.func.symm.trans hf'
  · intro hpc'
    cases hpc.symm.trans hpc'

theorem Here.lower (h : Here A zones img library ge f b o base i rs s) :
    ∃ l, lower (img.env f base) s.pc i = some l ∧ 4 * l.length = Expand.byteSize i ∧ Holds s.mem s.pc l := by
  obtain ⟨pre, suf, e, hn, h₁, -⟩ := find_split h.instr
  obtain ⟨out, hl, hh⟩ := h.placed.code
  rw [e] at hl
  have := lowerCode_split hl hh
  rw [unsigned_toNat] at h₁
  rwa [← h₁, ← h.next] at this

theorem Here.carryOk (h : Here A zones img library ge f b o base i rs s) : CarryOk rs s i := by
  intro hr
  obtain ⟨pre, suf, e, hn, h₁, h₂, -⟩ := find_split h.instr
  rw [unsigned_toNat] at h₂
  exact h.carry (by rw [h₂, needsCarry, hr]; rfl)

/-- Entering a function, or returning to one. -/
theorem World.enter (h : World A zones img library ge mem) (hv : Rep A v w) (hpc : rs' .PC = Expanded.enter ge v)
    (hs : s'.pc = w) : PcRel A ge rs' s' := by
  subst hs
  refine ⟨?_, ?_, ?_⟩
  · intro b o f hpc' hf
    rw [hpc] at hpc'
    cases v <;> simp only [Expanded.enter] at hpc' <;> try contradiction
    rename_i b₀ o₀
    obtain ⟨a, ha, hs⟩ := hv
    split at hpc'
    · rename_i f' hf'
      split at hpc'
      · rename_i n hn
        split at hpc'
        · rename_i entry
          cases hpc'
          cases hf.symm.trans hf'
          obtain ⟨base, hb, placed⟩ := h.internal _ _ hf
          cases ha.symm.trans hb
          obtain ⟨le, bytes⟩ := position_bytes hn
          obtain ⟨len, carry, start, -⟩ := checkCode_some placed.check
          have small : (POfs.repr (n : Int)).toNat = n := by
            simp only [POfs.repr, I64.repr, ofInt_natCast, BitVec.toNat_ofNat]
            omega
          refine ⟨a, ha, ?_, ?_⟩
          · rw [small, bytes, hs, unsigned_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          · intro hc
            rw [small] at hc
            cases n with
            | zero => rw [List.drop_zero, start] at hc; contradiction
            | succ n =>
              simp only [Expanded.entryPoint, Option.any_eq_true] at entry
              obtain ⟨j, hj, call⟩ := entry
              have lt : n < f.fn_code.length := by omega
              have e : f.fn_code = f.fn_code.take n ++ j :: f.fn_code.drop (n + 1) := by
                rw [← (List.getElem?_eq_some_iff.mp hj).2, List.getElem_cons_drop, List.take_append_drop]
              rw [e] at carry
              rw [carryOk_at carry (by simp [losesCarry, call])] at hc
              contradiction
        · contradiction
      · contradiction
    · rename_i no
      cases hpc'
      exact absurd hf (no _)
  · intro b ef hpc' hf
    rw [hpc] at hpc'
    cases v <;> simp only [Expanded.enter] at hpc' <;> try contradiction
    rename_i b₀ o₀
    obtain ⟨a, ha, hs⟩ := hv
    split at hpc'
    · rename_i f' hf'
      split at hpc' <;> try contradiction
      split at hpc' <;> try contradiction
      obtain ⟨rfl, -⟩ := Val.Vptr.inj hpc'
      cases hf.symm.trans hf'
    · cases hpc'
      rw [hs, ha]
      exact congrArg some (BitVec.add_zero a).symm
  · intro hpc'
    rw [hpc] at hpc'
    cases v <;> simp only [Expanded.enter] at hpc' <;> try contradiction
    · cases hpc'
      exact hv
    · split at hpc' <;> try contradiction
      split at hpc' <;> try contradiction
      split at hpc' <;> contradiction

end LCC.AArch64.Machine
