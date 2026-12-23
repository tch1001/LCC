/-
  Execution of the code that allocates and releases stack frames. The stack
  is one block; a frame is a range of it, and every access through the stack
  pointer finds it 16-aligned.
-/
import LCC.AArch64.ExpandAt
import LCC.AArch64.AsmImmediate

namespace LCC.AArch64.Expand
open Asm Asmgen Smallstep

/-- Straight-line execution of `c`, wherever it is placed. -/
inductive Exec (rel : Relocation) (ge : Genv) : Code → Regset → Mem → Regset → Mem → Prop where
  | nil {rs m} : Exec rel ge [] rs m rs m
  | cons {i c rs m rs₁ m₁ rs₂ m₂} (h : ∀ f, Expanded.exec rel ge f i rs m = .Next rs₁ m₁)
      (al : Expanded.usesSP i = true → Expanded.Aligned (rs .SP))
      (pc : rs₁ .PC = Val.offset_ptr (rs .PC) POfs.one)
      (tail : Exec rel ge c rs₁ m₁ rs₂ m₂) : Exec rel ge (i :: c) rs m rs₂ m₂

variable {rel : Relocation} {ge : Genv}

theorem Exec.append {a b : Code} {rs rs₁ rs₂ : Regset} {m m₁ m₂ : Mem}
    (h : Exec rel ge a rs m rs₁ m₁) (h' : Exec rel ge b rs₁ m₁ rs₂ m₂) :
    Exec rel ge (a ++ b) rs m rs₂ m₂ := by
  induction h with
  | nil => exact h'
  | cons h al pc _ ih => exact .cons h al pc (ih h')

theorem Exec.one {i : Instruction} {rs rs₁ : Regset} {m m₁ : Mem}
    (h : ∀ f, Expanded.exec rel ge f i rs m = .Next rs₁ m₁)
    (al : Expanded.usesSP i = true → Expanded.Aligned (rs .SP))
    (pc : rs₁ .PC = Val.offset_ptr (rs .PC) POfs.one) : Exec rel ge [i] rs m rs₁ m₁ :=
  .cons h al pc .nil

theorem Exec.steps [ExternalCalls] (abi : Archi.AbiKind) {c k : Code} {rs t : Regset} {m m' : Mem}
    (h : Exec rel ge c rs m t m') (loc : Located ge rs (c ++ k)) :
    Star (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m') ∧
      (c ≠ [] → Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m')) ∧
      Located ge t k ∧ SameBlock rs t := by
  induction h with
  | nil => exact ⟨.refl _, fun h => absurd rfl h, loc, fun _ h => h⟩
  | cons h al pc _ ih =>
    have step := step_at abi loc al h
    obtain ⟨star, _, after, same⟩ := ih (loc.next pc)
    exact ⟨.step step star rfl, fun _ => .left step star rfl, after,
      fun b hb => same b (same_block_next pc b hb)⟩

/-- Everything except the program counter and the listed registers. -/
def Keeps (l : List Preg) (rs t : Regset) : Prop := ∀ r, r ≠ .PC → r ∉ l → t r = rs r

theorem Keeps.refl (l : List Preg) (rs : Regset) : Keeps l rs rs := fun _ _ _ => rfl

theorem Keeps.trans {l : List Preg} {rs t u : Regset} (h : Keeps l rs t) (h' : Keeps l t u) :
    Keeps l rs u := fun r hr hl => (h' r hr hl).trans (h r hr hl)

theorem Keeps.wider {l l' : List Preg} {rs t : Regset} (h : Keeps l rs t) (sub : ∀ r ∈ l, r ∈ l') :
    Keeps l' rs t := fun r hr hl => h r hr (fun hm => hl (sub r hm))

theorem Keeps.next (rs : Regset) : Keeps [] rs (nextinstr rs) := fun _ hr _ => if_neg hr

theorem Keeps.write (rs : Regset) (r : Preg) (v : Val) : Keeps [r] rs (write rs r v) := by
  intro p hp hl
  have : p ≠ r := by simpa using hl
  simp [Asm.write, nextinstr, Asm.set, hp, this]

/-! ## Adding a constant to the stack pointer -/

theorem exec_moves {c k : Code} {rs t : Regset} (h : Executes exec_move c rs k t) (m : Mem) :
    ∃ p, c = p ++ k ∧ Exec rel ge p rs m t m := by
  induction h with
  | done => exact ⟨[], rfl, .nil⟩
  | @step i c k rs rs' rs'' h _ ih =>
    obtain ⟨p, rfl, run⟩ := ih
    refine ⟨i :: p, rfl, .cons (fun f => ?_) ?_ (exec_move_pc h) run⟩
    · refine exec_expanded (exec_instr_move rel ge f m h) ?_ ?_ <;> intros <;> rintro rfl <;> cases h
    · intro hs
      cases i <;> first | (cases h; done) | (cases hs; done)

theorem base_not_pc (r : Iregsp) : preg_of_iregsp r ≠ .PC := by cases r <;> simp [preg_of_iregsp]

private theorem read_written (rs : Regset) (r : Iregsp) (v : Val) :
    write rs (preg_of_iregsp r) v (preg_of_iregsp r) = v := by
  simp [write, nextinstr, Asm.set, base_not_pc]

private theorem write_next (rs : Regset) (r : Iregsp) (v : Val) :
    write rs (preg_of_iregsp r) v .PC = Val.offset_ptr (rs .PC) POfs.one := by
  simp [write, nextinstr, Asm.set, Ne.symm (base_not_pc r)]

private theorem exec_aux {ins : Iregsp → Iregsp → Int → Instruction} {op : Val → Int → Val}
    (execute : ∀ f d s n rs m, Expanded.exec rel ge f (ins d s n) rs m =
      .Next (write rs (preg_of_iregsp d) (op (rs (preg_of_iregsp s)) n)) m)
    (sp : ∀ a b n, Expanded.usesSP (ins a b n) = false)
    (compose : ∀ x a b, op (op x a) b = op x (a + b))
    (rd r1 : Iregsp) (n : Int) (rs : Regset) (m : Mem) :
    ∃ t, Exec rel ge (addimm_aux ins rd r1 n []) rs m t m ∧
      t (preg_of_iregsp rd) = op (rs (preg_of_iregsp r1)) n ∧ Keeps [preg_of_iregsp rd] rs t := by
  have one : ∀ s n rs, Exec rel ge [ins rd s n] rs m
      (write rs (preg_of_iregsp rd) (op (rs (preg_of_iregsp s)) n)) m := fun s n rs =>
    .one (fun f => execute f rd s n rs m) (by simp [sp]) (write_next _ _ _)
  simp only [addimm_aux]
  split
  next h =>
    have he : n % 4096 = n := by omega
    rw [he]
    exact ⟨_, one _ _ _, read_written _ _ _, .write _ _ _⟩
  next =>
    split
    next h =>
      rw [h, Int.sub_zero]
      exact ⟨_, one _ _ _, read_written _ _ _, .write _ _ _⟩
    next =>
      refine ⟨_, .append (one _ _ _) (one _ _ _), ?_, (Keeps.write _ _ _).trans (.write _ _ _)⟩
      rw [read_written, read_written, compose]
      congr 1
      omega

private theorem plus64 (x : Val) (a b : Int) :
    Val.addl (Val.addl x (.Vlong (I64.repr a))) (.Vlong (I64.repr b)) =
      Val.addl x (.Vlong (I64.repr (a + b))) := by
  rw [Val.addl_assoc]
  simp only [I64.repr, BitVec.ofInt_add]
  rfl

private theorem minus64 (x : Val) (a b : Int) :
    Val.subl (Val.subl x (.Vlong (I64.repr a))) (.Vlong (I64.repr b)) =
      Val.subl x (.Vlong (I64.repr (a + b))) := by
  simp only [Val.subl_addl_opp, I64.neg_repr, plus64, Int.neg_add]

theorem exec_addimm64 (rd r1 : Iregsp) (n : Int64) (safe : preg_of_iregsp r1 ≠ .IR .X16)
    (rs : Regset) (m : Mem) :
    ∃ t, Exec rel ge (addimm64 rd r1 n []) rs m t m ∧
      t (preg_of_iregsp rd) = Val.addl (rs (preg_of_iregsp r1)) (.Vlong n) ∧
      Keeps [preg_of_iregsp rd, .IR .X16] rs t := by
  unfold addimm64
  dsimp only
  split
  · obtain ⟨t, run, val, keep⟩ := exec_aux (rel := rel) (ge := ge) (ins := .Paddimm .X)
      (op := fun x a => Val.addl x (.Vlong (I64.repr a))) (by intros; rfl) (by intros; rfl) plus64
      rd r1 (I64.unsigned n) rs m
    refine ⟨t, run, ?_, keep.wider (by simp)⟩
    simpa [I64.repr_unsigned] using val
  split
  · obtain ⟨t, run, val, keep⟩ := exec_aux (rel := rel) (ge := ge) (ins := .Psubimm .X)
      (op := fun x a => Val.subl x (.Vlong (I64.repr a))) (by intros; rfl) (by intros; rfl) minus64
      rd r1 (I64.unsigned (I64.neg n)) rs m
    refine ⟨t, run, ?_, keep.wider (by simp)⟩
    simpa [I64.repr_unsigned, Val.subl_opp_addl] using val
  have extend : ∀ x : Int64, Asm.eval_extend (.Vlong x) (.EOuxtx I32.zero) = .Vlong x := by
    intro x
    change Val.Vlong (I64.shl' x I32.zero) = _
    rw [I64.shl'_zero]
  have finish : ∀ {x : Int64} {t : Regset} {i : Instruction} {v : Val}, Effect rs .X16 (.Vlong x) t →
      (∀ f, Expanded.exec rel ge f i t m = .Next (write t (preg_of_iregsp rd) v) m) →
      Expanded.usesSP i = false →
      ∃ u, Exec rel ge [i] t m u m ∧ u (preg_of_iregsp rd) = v ∧
        Keeps [preg_of_iregsp rd, .IR .X16] rs u := by
    intro x t i v eff h sp
    refine ⟨_, .one h (by simp [sp]) (write_next _ _ _), read_written _ _ _, ?_⟩
    refine Keeps.trans (t := t) ?_ ((Keeps.write _ _ _).wider (by simp))
    intro r hr hl
    exact eff.preserved r hr (fun e => hl (by simp [e]))
  split
  · obtain ⟨t, run, eff⟩ := loadimm64_correct .X16 (I64.neg n)
      [.Psubext rd r1 .X16 (.EOuxtx I32.zero)] rs
    obtain ⟨p, e, run⟩ := exec_moves (rel := rel) (ge := ge) run m
    obtain ⟨u, last, val, keep⟩ := finish (i := .Psubext rd r1 .X16 (.EOuxtx I32.zero)) eff
      (fun _ => rfl) rfl
    refine ⟨u, by rw [e]; exact run.append last, ?_, keep⟩
    rw [val, eff.preserved _ (base_not_pc _) safe, eff.result, extend, Val.subl_opp_addl]
  · obtain ⟨t, run, eff⟩ := loadimm64_correct .X16 n [.Paddext rd r1 .X16 (.EOuxtx I32.zero)] rs
    obtain ⟨p, e, run⟩ := exec_moves (rel := rel) (ge := ge) run m
    obtain ⟨u, last, val, keep⟩ := finish (i := .Paddext rd r1 .X16 (.EOuxtx I32.zero)) eff
      (fun _ => rfl) rfl
    refine ⟨u, by rw [e]; exact run.append last, ?_, keep⟩
    rw [val, eff.preserved _ (base_not_pc _) safe, eff.result, extend]

theorem addl_ptr (b : Block) (a k : Int) :
    Val.addl (.Vptr b (POfs.repr a)) (.Vlong (I64.repr k)) = .Vptr b (POfs.repr (a + k)) := by
  simp only [Val.addl, LCC.Archi.ptr64, if_true, POfs.of_int64_eq, POfs.add, POfs.repr, I64.add,
    I64.repr, BitVec.ofInt_add]

theorem exec_moveSP {rs : Regset} {b : Block} {a : Int} (sp : rs .SP = .Vptr b (POfs.repr a))
    (n : Int) (m : Mem) :
    ∃ t, Exec rel ge (moveSP n) rs m t m ∧ t .SP = .Vptr b (POfs.repr (a + n)) ∧
      Keeps [.SP, .IR .X16] rs t := by
  obtain ⟨t, run, val, keep⟩ := exec_addimm64 (rel := rel) (ge := ge) .XSP .XSP (I64.repr n)
    (by simp [preg_of_iregsp]) rs m
  refine ⟨t, run, ?_, keep⟩
  change t .SP = Val.addl (rs .SP) _ at val
  rw [val, sp, addl_ptr]

/-! ## Allocation -/

theorem aligned_ptr {b : Block} {a : Int} (h : a % 16 = 0) (lo : 0 ≤ a) (hi : a ≤ POfs.max_unsigned) :
    Expanded.Aligned (.Vptr b (POfs.repr a)) := by
  change POfs.unsigned (POfs.repr a) % 16 = 0
  rw [show POfs.unsigned (POfs.repr a) = a from I64.unsigned_repr _ lo hi, h]

theorem storev_at (chunk : MemoryChunk) (m : Mem) (b : Block) {a : Int} (v : Val) (lo : 0 ≤ a)
    (hi : a + size_chunk chunk ≤ POfs.max_unsigned) :
    Mem.storev chunk m (.Vptr b (POfs.repr a)) v = Mem.store chunk m b a v := by
  have pos := size_chunk_pos chunk
  have e : POfs.unsigned (POfs.repr a) = a := I64.unsigned_repr _ lo (by
    change a ≤ POfs.max_unsigned
    omega)
  have fits : a + size_chunk chunk ≤ I64.modulus := by
    have : I64.modulus = POfs.max_unsigned + 1 := rfl
    omega
  simp only [Mem.storev, e, if_pos fits]

theorem addl_eight (b : Block) (a : Int) :
    Val.addl (.Vptr b (POfs.repr a)) (.Vlong 8) = .Vptr b (POfs.repr (a + 8)) :=
  addl_ptr b a 8

theorem cfi_adjust (n : Int32) (rs : Regset) (m : Mem) :
    Exec rel ge [.Pcfi_adjust n] rs m (nextinstr rs) m :=
  .one (fun _ => rfl) (fun h => by cases h) rfl

/- The address is a variable here. With a concrete address the kernel would
   evaluate the bounds check of `Mem.storev` while it compares terms. -/
private theorem storePair_eq {u u' : Regset} {r₁ r₂ : Preg} {a : Asm.Addressing} {v : Val}
    {m m₁ m₂ : Mem} (addr : Expanded.address rel ge a u = (v, u'))
    (w : Expanded.writesBack a ≠ some r₁) (w' : Expanded.writesBack a ≠ some r₂)
    (s₁ : Mem.storev .Mint64 m v (u r₁) = some m₁)
    (s₂ : Mem.storev .Mint64 m₁ (Val.addl v (.Vlong 8)) (u r₂) = some m₂) :
    Expanded.storePair rel ge a r₁ r₂ u m = .Next (nextinstr u') m₂ := by
  unfold Expanded.storePair
  rw [if_neg (not_or.mpr ⟨w, w'⟩), addr]
  simp only [s₁, s₂]

/-- A pair of registers stored at a known address. -/
theorem exec_stp {u u' : Regset} {r₁ r₂ : Ireg} {a : Asm.Addressing} {b : Block} {x : Int}
    {m m₁ m₂ : Mem} (addr : Expanded.address rel ge a u = (.Vptr b (POfs.repr x), u'))
    (w : Expanded.writesBack a ≠ some (.IR r₁)) (w' : Expanded.writesBack a ≠ some (.IR r₂))
    (lo : 0 ≤ x) (hi : x + 16 ≤ POfs.max_unsigned)
    (s₁ : Mem.store .Mint64 m b x (u (.IR r₁)) = some m₁)
    (s₂ : Mem.store .Mint64 m₁ b (x + 8) (u (.IR r₂)) = some m₂) (f : Function) :
    Expanded.exec rel ge f (.Pstp r₁ r₂ a) u m = .Next (nextinstr u') m₂ := by
  have hi₁ : x + size_chunk .Mint64 ≤ POfs.max_unsigned := by change x + 8 ≤ _; omega
  have hi₂ : x + 8 + size_chunk .Mint64 ≤ POfs.max_unsigned := by change x + 8 + 8 ≤ _; omega
  have store₁ := (storev_at .Mint64 m b (u (.IR r₁)) lo hi₁).trans s₁
  have store₂ := (storev_at .Mint64 m₁ b (u (.IR r₂)) (by omega) hi₂).trans s₂
  exact storePair_eq addr w w' store₁ ((congrArg (Mem.storev .Mint64 m₁ · (u (.IR r₂)))
    (addl_eight b x)).trans store₂)

theorem frameOk_spec {sz : Int} {link ra : Ptrofs} (h : frameOk sz link ra = true) :
    sz % 16 = 0 ∧ POfs.unsigned link % 8 = 0 ∧ POfs.unsigned ra = POfs.unsigned link + 8 ∧
      POfs.unsigned link + 16 ≤ sz ∧ sz + saveArea ≤ I64.max_signed := by
  simp only [frameOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- After X15 has received the caller's stack pointer: the frame of size
    `sz` ends at `top`, and the back link and return address are stored. -/
theorem exec_allocate {sz top : Int} {link ra : Ptrofs} {b : Block} {rs : Regset} {m m₁ m₂ : Mem}
    (ok : frameOk sz link ra = true) (sp : rs .SP = .Vptr b (POfs.repr top))
    (fit : sz ≤ top) (hi : top ≤ POfs.max_unsigned) (al : top % 16 = 0)
    (saveSP : Mem.store .Mint64 m b (top - sz + POfs.unsigned link) (rs (.IR .X15)) = some m₁)
    (saveRA : Mem.store .Mint64 m₁ b (top - sz + POfs.unsigned ra) (rs (.IR .X30)) = some m₂) :
    ∃ t, Exec rel ge (allocate sz link).tail rs m t m₂ ∧ t .SP = .Vptr b (POfs.repr (top - sz)) ∧
      Keeps [.SP, .IR .X16] rs t := by
  obtain ⟨sz16, l8, hra, lsz, _⟩ := frameOk_spec ok
  have l0 : 0 ≤ POfs.unsigned link := (I64.unsigned_range link).1
  rw [hra] at saveRA
  unfold allocate
  simp only [List.tail_cons]
  clear ok
  generalize POfs.unsigned link = l at *
  -- STP to a base whose sum with the offset is the link slot.
  have pair : ∀ {u : Regset} {a : Asm.Addressing} {u' : Regset},
      Expanded.address rel ge a u = (.Vptr b (POfs.repr (top - sz + l)), u') →
      Expanded.writesBack a ≠ some (.IR .X15) → Expanded.writesBack a ≠ some (.IR .X30) →
      u (.IR .X15) = rs (.IR .X15) → u (.IR .X30) = rs (.IR .X30) →
      ∀ f, Expanded.exec rel ge f (.Pstp .X15 .X30 a) u m = .Next (nextinstr u') m₂ := by
    intro u a u' addr w w' h15 h30 f
    exact exec_stp addr w w' (by omega) (by omega) (h15 ▸ saveSP)
      (by rw [h30, show top - sz + l + 8 = top - sz + (l + 8) from by omega]; exact saveRA) f
  -- The second move, from the link slot down to the base of the frame.
  have down : ∀ {u : Regset}, u .SP = .Vptr b (POfs.repr (top - sz + l)) →
      ∃ t, Exec rel ge (if 0 < l then moveSP (-l) ++ [.Pcfi_adjust (I32.repr l)] else []) u m₂ t m₂ ∧
        t .SP = .Vptr b (POfs.repr (top - sz)) ∧ Keeps [.SP, .IR .X16] u t := by
    intro u hu
    split
    · obtain ⟨t, run, val, keep⟩ := exec_moveSP (rel := rel) (ge := ge) hu (-l) m₂
      refine ⟨nextinstr t, run.append (cfi_adjust _ _ _), ?_,
        keep.trans ((Keeps.next _).wider (by simp))⟩
      change t .SP = _
      rw [val]
      congr 2
      omega
    · obtain rfl : l = 0 := by omega
      exact ⟨u, .nil, by simpa using hu, .refl _ _⟩
  split
  · -- Both moves; the first one is a pre-indexed STP.
    let u := Asm.set rs .SP (.Vptr b (POfs.repr (top - sz + l)))
    have store := pair (u := rs) (a := .ADpreincr .XSP (I64.repr (-(sz - l)))) (u' := u) (by
        simp only [Expanded.address, preg_of_iregsp, sp, addl_ptr]
        rw [show top + -(sz - l) = top - sz + l from by omega]) (by simp [Expanded.writesBack, preg_of_iregsp])
      (by simp [Expanded.writesBack, preg_of_iregsp]) rfl rfl
    obtain ⟨t, run, val, keep⟩ := down (u := nextinstr (nextinstr u)) rfl
    refine ⟨t, .append (a := [_, _]) (.cons store (fun _ => sp ▸ aligned_ptr al (by omega) hi) rfl
      (cfi_adjust _ _ _)) run, val, Keeps.trans ?_ keep⟩
    intro r hr hl
    have : r ≠ .SP := fun e => hl (by simp [e])
    simp [u, nextinstr, Asm.set, hr, this]
  · split
    · -- Both moves; the first one ends at an aligned link slot.
      rename_i hl16
      obtain ⟨t₁, run₁, val₁, keep₁⟩ := exec_moveSP (rel := rel) (ge := ge) sp (-(sz - l)) m
      rw [show top + -(sz - l) = top - sz + l from by omega] at val₁
      let u := nextinstr t₁
      have store := pair (u := u) (a := .ADimm .XSP I64.zero) (u' := u) (by
          simp only [Expanded.address, Asm.eval_addressing, preg_of_iregsp]
          change (Val.addl (t₁ .SP) _, u) = _
          rw [val₁, show I64.zero = I64.repr 0 from rfl, addl_ptr, Int.add_zero])
        (by simp [Expanded.writesBack]) (by simp [Expanded.writesBack])
        (keep₁ (.IR .X15) (by simp) (by simp)) (keep₁ (.IR .X30) (by simp) (by simp))
      obtain ⟨t, run, val, keep⟩ := down (u := nextinstr u) val₁
      refine ⟨t, ?_, val, (keep₁.trans ((Keeps.next _).wider (by simp))).trans
        (((Keeps.next _).wider (by simp)).trans keep)⟩
      have mid : Exec rel ge [.Pcfi_adjust (I32.repr (sz - l)), .Pstp .X15 .X30 (.ADimm .XSP I64.zero)]
          t₁ m (nextinstr u) m₂ :=
        .cons (fun _ => rfl) (fun h => by cases h) rfl
          (.one store (fun _ => by
            change Expanded.Aligned (t₁ .SP)
            rw [val₁]
            exact aligned_ptr (by omega) (by omega) (by omega)) rfl)
      exact (run₁.append mid).append run
    · -- One move, then a store at the final address.
      obtain ⟨t₁, run₁, val₁, keep₁⟩ := exec_moveSP (rel := rel) (ge := ge) sp (-sz) m
      rw [show top + -sz = top - sz from by omega] at val₁
      let u := nextinstr t₁
      have keepu : Keeps [.SP, .IR .X16] rs u := keep₁.trans ((Keeps.next _).wider (by simp))
      have cfi : Exec rel ge [.Pcfi_adjust (I32.repr sz)] t₁ m u m := cfi_adjust _ _ _
      split
      · have store := pair (u := u) (a := .ADimm .XSP (I64.repr l)) (u' := u) (by
            simp only [Expanded.address, Asm.eval_addressing, preg_of_iregsp]
            change (Val.addl (t₁ .SP) _, u) = _
            rw [val₁, addl_ptr])
          (by simp [Expanded.writesBack]) (by simp [Expanded.writesBack])
          (keepu (.IR .X15) (by simp) (by simp)) (keepu (.IR .X30) (by simp) (by simp))
        refine ⟨nextinstr u, run₁.append (.append (a := [_]) cfi (.one store (fun _ => ?_) rfl)), val₁,
          keepu.trans ((Keeps.next _).wider (by simp))⟩
        change Expanded.Aligned (t₁ .SP)
        rw [val₁]
        exact aligned_ptr (by omega) (by omega) (by omega)
      · obtain ⟨t₂, run₂, val₂, keep₂⟩ := exec_addimm64 (rel := rel) (ge := ge) (.RR1 .X16) .XSP
          (I64.repr l) (by simp [preg_of_iregsp]) u m
        have val₂ : t₂ (.IR .X16) = .Vptr b (POfs.repr (top - sz + l)) := by
          change t₂ (.IR .X16) = Val.addl (t₁ .SP) _ at val₂
          rw [val₂, val₁, addl_ptr]
        have keep₂ : Keeps [.IR .X16] u t₂ := keep₂.wider (by simp [preg_of_iregsp])
        have keep : Keeps [.SP, .IR .X16] rs t₂ := keepu.trans (keep₂.wider (by simp))
        have store := pair (u := t₂) (a := .ADimm (.RR1 .X16) I64.zero) (u' := t₂) (by
            simp only [Expanded.address, Asm.eval_addressing, preg_of_iregsp]
            rw [val₂, show I64.zero = I64.repr 0 from rfl, addl_ptr, Int.add_zero])
          (by simp [Expanded.writesBack]) (by simp [Expanded.writesBack])
          (keep (.IR .X15) (by simp) (by simp)) (keep (.IR .X30) (by simp) (by simp))
        rw [addimm64_append]
        refine ⟨nextinstr t₂, run₁.append (.append (a := [_]) cfi (run₂.append
          (.one store (fun h => by cases h) rfl))), ?_, keep.trans ((Keeps.next _).wider (by simp))⟩
        exact (keep₂ .SP (by simp) (by simp)).trans val₁

/-! ## Saving argument registers -/

/-- Memory `m'` results from `m` by stores inside the range `[lo, hi)` of `b`. -/
inductive Fills (b : Block) (lo hi : Int) : Mem → Mem → Prop where
  | refl {m} : Fills b lo hi m m
  | store {m m₁ m₂ chunk a v} (h : Mem.store chunk m b a v = some m₁) (hl : lo ≤ a)
      (hh : a + size_chunk chunk ≤ hi) (tail : Fills b lo hi m₁ m₂) : Fills b lo hi m m₂

theorem Fills.trans {b : Block} {lo hi : Int} {m m₁ m₂ : Mem} (h : Fills b lo hi m m₁)
    (h' : Fills b lo hi m₁ m₂) : Fills b lo hi m m₂ := by
  induction h with
  | refl => exact h'
  | store s hl hh _ ih => exact .store s hl hh (ih h')

theorem Fills.perm {b : Block} {lo hi : Int} {m m' : Mem} (h : Fills b lo hi m m') (b' : Block)
    (ofs : Int) (k : PermKind) (p : Permission) : Mem.perm m' b' ofs k p ↔ Mem.perm m b' ofs k p := by
  induction h with
  | refl => exact Iff.rfl
  | store s _ _ _ ih =>
    exact ih.trans ⟨Mem.perm_store_2 _ _ _ _ _ _ s _ _ _ _, Mem.perm_store_1 _ _ _ _ _ _ s _ _ _ _⟩

/-- A store of a register into the save area, at an offset from SP. -/
inductive Spill : Instruction → Prop where
  | pair (r₁ r₂ : Ireg) (k : Int) (lo : 0 ≤ k) (al : k % 8 = 0) (hi : k + 16 ≤ saveArea) :
      Spill (.Pstp r₁ r₂ (.ADimm .XSP (I64.repr k)))
  | int (r : Ireg) (k : Int) (lo : 0 ≤ k) (al : k % 8 = 0) (hi : k + 8 ≤ saveArea) :
      Spill (.Pstrx r (.ADimm .XSP (I64.repr k)))
  | float (r : Freg) (k : Int) (lo : 0 ≤ k) (al : k % 8 = 0) (hi : k + 8 ≤ saveArea) :
      Spill (.Pstrd r (.ADimm .XSP (I64.repr k)))

theorem saves_spill (ir fr : Nat) : ∀ i ∈ saveInts ir ++ saveFloats fr, Spill i := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · unfold saveInts at hi
    split at hi <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    · rcases hi with rfl | rfl | rfl | rfl <;> exact .pair _ _ _ (by decide) (by decide) (by decide)
    · rcases hi with rfl | rfl | rfl | rfl <;> first
        | exact .int _ _ (by decide) (by decide) (by decide)
        | exact .pair _ _ _ (by decide) (by decide) (by decide)
    · rcases hi with rfl | rfl | rfl <;> exact .pair _ _ _ (by decide) (by decide) (by decide)
    · rcases hi with rfl | rfl | rfl <;> first
        | exact .int _ _ (by decide) (by decide) (by decide)
        | exact .pair _ _ _ (by decide) (by decide) (by decide)
    · rcases hi with rfl | rfl <;> exact .pair _ _ _ (by decide) (by decide) (by decide)
    · rcases hi with rfl | rfl <;> first
        | exact .int _ _ (by decide) (by decide) (by decide)
        | exact .pair _ _ _ (by decide) (by decide) (by decide)
    · subst hi; exact .pair _ _ _ (by decide) (by decide) (by decide)
    · subst hi; exact .int _ _ (by decide) (by decide) (by decide)
  · obtain ⟨⟨r, k⟩, hp, rfl⟩ := List.mem_map.mp hi
    have hp := List.mem_of_mem_drop hp
    simp only [floatParams, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .float _ _ (by decide) (by decide) (by decide)

private theorem store_eq {u u' : Regset} {r : Preg} {a : Asm.Addressing} {v : Val} {chunk : MemoryChunk}
    {m m₁ : Mem} (addr : Expanded.address rel ge a u = (v, u'))
    (w : Expanded.writesBack a ≠ some r) (s : Mem.storev chunk m v (u r) = some m₁) :
    Expanded.store rel ge chunk a r u m = .Next (nextinstr u') m₁ := by
  unfold Expanded.store
  rw [if_neg w, addr]
  simp only [s]

private theorem exec_store_eq {u : Regset} {a : Asm.Addressing} {v w : Val} {chunk : MemoryChunk}
    {m m₁ : Mem} (addr : Asm.eval_addressing rel ge a u = v)
    (s : Mem.storev chunk m v w = some m₁) :
    exec_store rel ge chunk a w u m = .Next (nextinstr u) m₁ := by
  unfold exec_store
  rw [addr]
  simp only [s]

/-- Stores into a freeable range succeed, whatever is stored. -/
theorem exec_spills {base : Int} {b : Block} (lo : 0 ≤ base) (hi : base + saveArea ≤ POfs.max_unsigned)
    (al : base % 16 = 0) :
    ∀ {c : Code} {rs : Regset} {m : Mem}, (∀ i ∈ c, Spill i) → rs .SP = .Vptr b (POfs.repr base) →
      Mem.range_perm m b base (base + saveArea) .Cur .Freeable →
      ∃ t m', Exec rel ge c rs m t m' ∧ Fills b base (base + saveArea) m m' ∧ Keeps [] rs t := by
  have store : ∀ {m : Mem} (chunk : MemoryChunk) (v : Val) (k : Int),
      size_chunk chunk = 8 → align_chunk chunk = 8 → 0 ≤ k → k % 8 = 0 → k + 8 ≤ saveArea →
      Mem.range_perm m b base (base + saveArea) .Cur .Freeable →
      ∃ m', Mem.storev chunk m (.Vptr b (POfs.repr (base + k))) v = some m' ∧
        Fills b base (base + saveArea) m m' ∧
        Mem.range_perm m' b base (base + saveArea) .Cur .Freeable := by
    intro m chunk v k size align klo k8 khi perm
    obtain ⟨m', h⟩ := Mem.valid_access_store m chunk b (base + k) v ⟨fun o ho =>
      Mem.perm_implies _ _ _ _ _ _ (perm o (by omega)) (by constructor), by rw [align]; omega⟩
    refine ⟨m', ?_, .store h (by omega) (by omega) .refl, fun o ho => Mem.perm_store_1 _ _ _ _ _ _ h _ _ _ _ (perm o ho)⟩
    rw [storev_at _ _ _ _ (by omega) (by omega), h]
  intro c
  induction c with
  | nil => exact fun _ _ _ => ⟨_, _, .nil, .refl, .refl _ _⟩
  | cons i c ih =>
    intro rs m all sp perm
    have ali : Expanded.usesSP i = true → Expanded.Aligned (rs .SP) := fun _ =>
      sp ▸ aligned_ptr al lo (by simp only [saveArea] at hi; omega)
    have tail : ∀ {m' : Mem}, Mem.range_perm m' b base (base + saveArea) .Cur .Freeable →
        Fills b base (base + saveArea) m m' →
        (∀ f, Expanded.exec rel ge f i rs m = .Next (nextinstr rs) m') →
        ∃ t m', Exec rel ge (i :: c) rs m t m' ∧ Fills b base (base + saveArea) m m' ∧ Keeps [] rs t := by
      intro m' perm' fills h
      obtain ⟨t, m₂, run, fills', keep⟩ := ih (rs := nextinstr rs) (fun j hj => all j (by simp [hj])) sp perm'
      exact ⟨t, m₂, .cons h ali rfl run, fills.trans fills', (Keeps.next _).trans keep⟩
    have at_sp : ∀ k, Expanded.address rel ge (.ADimm .XSP (I64.repr k)) rs =
        (.Vptr b (POfs.repr (base + k)), rs) := by
      intro k
      change (Val.addl (rs .SP) _, rs) = _
      rw [sp, addl_ptr]
    cases all i (by simp) with
    | pair r₁ r₂ k klo k8 khi =>
      obtain ⟨m₁, s₁, f₁, p₁⟩ := store .Mint64 (rs (.IR r₁)) k rfl rfl klo k8 (by omega) perm
      obtain ⟨m₂, s₂, f₂, p₂⟩ := store .Mint64 (rs (.IR r₂)) (k + 8) rfl rfl (by omega) (by omega)
        (by omega) p₁
      refine tail p₂ (f₁.trans f₂) (fun f => storePair_eq (at_sp k) nofun nofun s₁ ?_)
      rw [addl_eight, Int.add_assoc]
      exact s₂
    | int r k klo k8 khi =>
      obtain ⟨m₁, s₁, f₁, p₁⟩ := store .Mint64 (rs (.IR r)) k rfl rfl klo k8 khi perm
      exact tail p₁ f₁ (fun f => store_eq (at_sp k) nofun s₁)
    | float r k klo k8 khi =>
      obtain ⟨m₁, s₁, f₁, p₁⟩ := store .Mfloat64 (rs (.FR r)) k rfl rfl klo k8 khi perm
      exact tail p₁ f₁ (fun f => exec_store_eq (congrArg Prod.fst (at_sp k)) s₁)

end LCC.AArch64.Expand
