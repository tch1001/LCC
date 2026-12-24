/-
  The code of builtins in the expanded program: copies in pieces and with
  string moves, square roots and byte swaps.
-/
import LCC.X86.AsmexpandProof.Static.Instr

namespace LCC.AsmexpandProof.Static
open Asm Asmgen Asmgenproof Smallstep Ireg

attribute [local instance] origin

variable {F : Open.Meaning} {H : Raw.Marks} {ge : genv} {xf : Asm.Function} {fb : Block} {rs rs' : regset} {k c : code}
    {m m' tm : Mem} {ms : List Bool} {o : Ptrofs}

/-! ## Addresses -/

theorem eval_avoids {r : ireg} {a : addrmode} (h : avoids r a = true) (keep : ∀ s, s ≠ r → rs' (.IR s) = rs (.IR s)) :
    eval_addrmode ge a rs' = eval_addrmode ge a rs := by
  cases a with
  | Addrmode b x c =>
    simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at h
    have hb : ∀ s, b = some s → rs' (.IR s) = rs (.IR s) := fun s e => keep s fun e' => h.1 (e' ▸ e)
    have hx : ∀ s n, x = some (s, n) → rs' (.IR s) = rs (.IR s) := fun s n e => keep s fun e' => h.2 (by rw [e, e']; rfl)
    unfold eval_addrmode eval_addrmode64
    simp only [show LCC.Archi.ptr64 = true from rfl, if_true]
    congr 1
    · cases b with
      | none => rfl
      | some s => exact hb s rfl
    · congr 1
      rcases x with _ | ⟨s, n⟩
      · rfl
      · simp only [hx s n rfl]

theorem avoids_offset (r : ireg) (a : addrmode) (d : Int) : avoids r (Asmexpand.offset_addressing a d) = avoids r a := by
  cases a
  rfl

theorem offset_offset (a : addrmode) (d e : Int) :
    Asmexpand.offset_addressing (Asmexpand.offset_addressing a d) e = Asmexpand.offset_addressing a (d + e) := by
  rcases a with ⟨b, x, n | ⟨id, n⟩⟩
  · simp only [Asmexpand.offset_addressing, Int.add_assoc]
  · simp only [Asmexpand.offset_addressing, POfs.add_assoc, repr_add]

/-- The address `a` and those after it, in the state `rs`. -/
def Points (ge : genv) (rs : regset) (a : addrmode) (b : Block) (o : Ptrofs) : Prop :=
  ∀ d : Int, eval_addrmode ge (Asmexpand.offset_addressing a d) rs = .Vptr b (POfs.add o (POfs.repr d))

theorem offset_zero (a : addrmode) : Asmexpand.offset_addressing a 0 = a := by
  rcases a with ⟨b, x, n | ⟨id, n⟩⟩
  · simp only [Asmexpand.offset_addressing, Int.add_zero]
  · simp only [Asmexpand.offset_addressing, show POfs.repr 0 = POfs.zero from rfl, POfs.add_zero]

theorem Points.here {a : addrmode} {b : Block} (h : Points ge rs a b o) : eval_addrmode ge a rs = .Vptr b o := by
  have := h 0
  rwa [offset_zero, show POfs.repr 0 = POfs.zero from rfl, POfs.add_zero] at this

theorem Points.shift {a : addrmode} {b : Block} (h : Points ge rs a b o) (d : Int) :
    Points ge rs (Asmexpand.offset_addressing a d) b (POfs.add o (POfs.repr d)) := by
  intro e
  rw [offset_offset, h, POfs.add_assoc, repr_add]

theorem Points.keep {a : addrmode} {b : Block} {r : ireg} (h : Points ge rs a b o) (av : avoids r a = true)
    (keep : ∀ s, s ≠ r → rs' (.IR s) = rs (.IR s)) : Points ge rs' a b o := by
  intro d
  rw [eval_avoids (by rw [avoids_offset]; exact av) keep]
  exact h d

private theorem eval_linear (r : ireg) (n : Int) :
    eval_addrmode ge (Asmexpand.linear_addr r n) rs = Val.addl (rs (.IR r)) (.Vlong (I64.repr n)) := by
  change Val.addl _ (.Vlong (I64.add I64.zero (I64.repr n))) = _
  rw [show I64.add I64.zero (I64.repr n) = I64.repr n from I64.add_zero_l _]

private theorem addl_pointer (b : Block) (n : Int64) : Val.addl (.Vptr b o) (.Vlong n) = .Vptr b (POfs.add o n) := by
  simp only [Val.addl, show LCC.Archi.ptr64 = true from rfl, if_true, POfs.of_int64_eq]

theorem points_linear {r : ireg} {b : Block} (h : rs (.IR r) = .Vptr b o) (n : Int) :
    Points ge rs (Asmexpand.linear_addr r n) b (POfs.add o (POfs.repr n)) := by
  intro d
  change eval_addrmode ge (Asmexpand.linear_addr r (n + d)) rs = _
  rw [eval_linear, h, addl_pointer, POfs.add_assoc, repr_add]
  rfl

/-- The operand of a copy, in the target. -/
theorem address_points {p : Mach.program} {xp : Asm.program} (link : Linked p H xp) {j : Meminj} {b₀ stk b : Block} {δ : Int}
    {mrs : Mach.regset} {a : BuiltinArg mreg} {am : addrmode} (h : addressOf (map_builtin_arg preg_of a) = some am)
    (ev : EvalBuiltinArg (Genv.to_senv (Genv.globalenv p)) mrs (.Vptr b₀ POfs.zero) m a (.Vptr b o))
    (regs : Related j mrs (rs ∘ preg_of)) (sp : rs (.IR RSP) = .Vptr stk (POfs.repr δ)) (frame : j b₀ = some (stk, δ))
    (globals : ∀ b, Pos.lt b (Genv.globalenv p).genv_next → j b = some (b, 0)) :
    ∃ b' d, j b = some (b', d) ∧ Points (Genv.globalenv xp) rs am b' (POfs.add o (POfs.repr d)) := by
  have reg : ∀ {r : mreg} {i : ireg} {b o}, preg_of r = .IR i → mrs r = .Vptr b o →
      ∃ b' d, j b = some (b', d) ∧ rs (.IR i) = .Vptr b' (POfs.add o (POfs.repr d)) := by
    intro r i b o e v
    have : Val.inject j (mrs r) (rs (preg_of r)) := regs r
    rw [e, v] at this
    generalize rs (.IR i) = w at this ⊢
    cases this with
    | inject_ptr _ _ b' _ d hj eq => exact ⟨b', d, hj, congrArg _ eq⟩
  cases a with
  | BA r =>
    cases e : preg_of r with
    | IR i =>
      simp only [map_builtin_arg, e, addressOf] at h
      cases h
      generalize ew : Val.Vptr b o = w at ev
      cases ev
      obtain ⟨b', d, hj, v⟩ := reg e ew.symm
      refine ⟨b', d, hj, ?_⟩
      have := points_linear (ge := Genv.globalenv xp) v 0
      rwa [show POfs.repr 0 = POfs.zero from rfl, POfs.add_zero] at this
    | _ => simp [map_builtin_arg, e, addressOf] at h
  | BA_addrstack ofs =>
    cases h
    generalize ew : Val.Vptr b o = w at ev
    cases ev
    obtain ⟨rfl, e⟩ : b = b₀ ∧ o = POfs.add POfs.zero ofs := by
      injection ew with h₁ h₂
      exact ⟨h₁, h₂⟩
    rw [show POfs.add POfs.zero ofs = ofs from I64.add_zero_l _] at e
    subst e
    refine ⟨stk, δ, frame, ?_⟩
    have := points_linear (ge := Genv.globalenv xp) sp (POfs.unsigned o)
    rwa [show POfs.repr (POfs.unsigned o) = o from I64.repr_unsigned o, POfs.add_commut] at this
  | BA_addrglobal id ofs =>
    cases h
    generalize ew : Val.Vptr b o = w at ev
    cases ev
    unfold Senv.symbol_address at ew
    split at ew <;> try contradiction
    next b' hb =>
    cases ew
    refine ⟨b, 0, globals _ ((Genv.globalenv p).genv_symb_range hb), fun d => ?_⟩
    have sym : ∀ x, Genv.symbol_address (Genv.globalenv xp) id x = .Vptr b x := by
      intro x
      unfold Genv.symbol_address
      rw [link.symbols id, show Genv.find_symbol (Genv.globalenv p) id = some b from hb]
    change Val.addl (.Vlong I64.zero) (Val.addl (.Vlong I64.zero) (Genv.symbol_address (Genv.globalenv xp) id
      (POfs.add o (POfs.repr d)))) = _
    rw [sym, show POfs.repr 0 = POfs.zero from rfl, POfs.add_zero]
    change Val.Vptr b (POfs.add (POfs.add _ POfs.zero) POfs.zero) = _
    rw [POfs.add_zero, POfs.add_zero]
  | BA_addptr x y =>
    cases x with
    | BA r =>
      cases y with
      | BA_long n =>
        cases e : preg_of r with
        | IR i =>
          simp only [map_builtin_arg, e, addressOf] at h
          cases h
          generalize ew : Val.Vptr b o = w at ev
          cases ev with
          | eval_BA_addptr _ _ v₁ v₂ h₁ h₂ =>
          cases h₂
          generalize ev' : v₁ = w at h₁
          cases h₁
          rw [if_pos (show LCC.Archi.ptr64 = true from rfl)] at ew
          cases v : mrs r with
          | Vptr b₁ o₁ =>
            rw [ev', v, addl_pointer] at ew
            obtain ⟨rfl, rfl⟩ : b = b₁ ∧ o = POfs.add o₁ n := by
              injection ew with h₁ h₂
              exact ⟨h₁, h₂⟩
            obtain ⟨b', d, hj, v'⟩ := reg e v
            refine ⟨b', d, hj, ?_⟩
            have := points_linear (ge := Genv.globalenv xp) v' (I64.signed n)
            rwa [show POfs.repr (I64.signed n) = n from I64.repr_signed n, POfs.add_assoc,
              POfs.add_commut (POfs.repr d), ← POfs.add_assoc] at this
          | _ => rw [ev', v] at ew; cases ew
        | _ => simp [map_builtin_arg, e, addressOf] at h
      | _ => cases e : preg_of r <;> simp [map_builtin_arg, e, addressOf] at h
    | _ => simp [map_builtin_arg, addressOf] at h
  | _ => simp [map_builtin_arg, addressOf] at h

/-! ## Memory -/

/-- Two areas of `n` bytes are the same or do not meet. -/
def Clear (sb db : Block) (s d n : Int) : Prop := sb ≠ db ∨ s = d ∨ s + n ≤ d ∨ d + n ≤ s

/-- A copy is one of the first `w` bytes and then one of the rest. -/
theorem copy_split {sb db : Block} {s d w n : Int} {l : List Memval} (hw : 0 ≤ w) (hn : 0 ≤ n)
    (load : Mem.loadbytes m sb s (w + n) = some l) (store : Mem.storebytes m db d l = some m')
    (sep : Clear sb db s d (w + n)) :
    ∃ l₁ m₁ l₂, Mem.loadbytes m sb s w = some l₁ ∧ Mem.storebytes m db d l₁ = some m₁ ∧
      Mem.loadbytes m₁ sb (s + w) n = some l₂ ∧ Mem.storebytes m₁ db (d + w) l₂ = some m' ∧
      Clear sb db s d w ∧ Clear sb db (s + w) (d + w) n := by
  obtain ⟨l₁, l₂, h₁, h₂, rfl⟩ := Mem.loadbytes_split _ _ _ _ _ _ load (by omega) (by omega)
  obtain ⟨m₁, h₃, h₄⟩ := Mem.storebytes_split _ _ _ _ _ _ store
  have len : (l₁.length : Int) = w := by
    have := Mem.loadbytes_length _ _ _ _ _ h₁
    omega
  rw [len] at h₄
  refine ⟨l₁, m₁, l₂, h₁, h₃, ?_, h₄, ?_, ?_⟩
  · rw [Mem.loadbytes_storebytes_other _ _ _ _ _ h₃ _ _ _ (by omega)]
    · exact h₂
    · rcases sep with h | h | h | h
      · exact .inl h
      all_goals right; omega
  all_goals
    rcases sep with h | h | h | h
    · exact .inl h
    all_goals (refine .inr ?_; omega)

theorem unsigned_step {o : Ptrofs} {w : Int} (h₀ : 0 ≤ w) (h : POfs.unsigned o + w ≤ POfs.max_unsigned) :
    POfs.unsigned (POfs.add o (POfs.repr w)) = POfs.unsigned o + w := by
  have := (I64.unsigned_range o).1
  have e : POfs.add o (POfs.repr w) = POfs.repr (POfs.unsigned o + w) := by
    rw [← repr_add, show POfs.repr (POfs.unsigned o) = o from I64.repr_unsigned o]
  rw [e]
  exact unsigned_small (by show 0 ≤ I64.unsigned o + w; omega) h

/-! ## Pieces -/

/-- The sizes that a piece may have. -/
def Width (w : Nat) : Prop := w = 8 ∨ w = 4 ∨ w = 2 ∨ w = 1

theorem piece_pair {src dst : addrmode} {w : Nat} (h : Width w) :
    Raw.pair (piece src dst w).1 (piece src dst w).2 = some (RCX, src, dst, w) := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

def after (rs : regset) : regset := nextinstr (nextinstr (Pregmap.set (.IR RCX) .Vundef rs))

theorem after_other {r : preg} (h : data_preg r = true) (hr : r ≠ .IR RCX) : after rs r = rs r :=
  ((nextinstr_other _ _ h).trans (nextinstr_other _ _ h)).trans (Pregmap.gso _ _ _ _ hr)

/-- One piece. -/
theorem piece_step {src dst : addrmode} {w : Nat} (hw : Width w) {sb db : Block} {so d : Ptrofs} {l : List Memval}
    (loc : Here H fb xf o ((piece src dst w).1 :: (piece src dst w).2 :: c) (true :: false :: ms))
    (len : list_length_z xf.fn_code ≤ POfs.max_unsigned) (pc : rs .PC = .Vptr fb o)
    (fn : Genv.find_funct_ptr ge fb = some (.Internal xf))
    (hs : eval_addrmode ge src rs = .Vptr sb so) (hd : eval_addrmode ge dst rs = .Vptr db d) (av : avoids RCX dst = true)
    (load : Mem.loadbytes m sb (POfs.unsigned so) w = some l)
    (store : Mem.storebytes m db (POfs.unsigned d) l = some m') :
    Raw.Step F H ge (.State rs m) E0 (.State (after rs) m') ∧
      ∃ o', after rs .PC = .Vptr fb o' ∧ Here H fb xf o' c ms := by
  obtain ⟨loc₁, e₁⟩ := loc.next len
  obtain ⟨loc₂, _⟩ := loc₁.next len
  have at_ : Raw.copyAt H ge rs = some (RCX, src, dst, w) := by
    unfold Raw.copyAt
    rw [pc]
    dsimp only
    rw [show H fb (POfs.unsigned o) = true by simpa using loc.marks 0, if_pos rfl, fn]
    dsimp only
    rw [find_instr_tail loc.tail, ← e₁, find_instr_tail loc₁.tail]
    exact piece_pair hw
  refine ⟨?_, _, ?_, loc₂⟩
  · change Raw.tick F H ge _ = _
    simp only [Raw.tick, at_, Raw.copy, hs]
    rw [eval_avoids av fun s hs => Pregmap.gso _ _ _ _ fun e => hs (Preg.IR.inj e), hd]
    simp only [load, store, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    rfl
  · change Val.offset_ptr (Val.offset_ptr (rs .PC) POfs.one) POfs.one = _
    rw [pc]
    rfl

/-- All pieces of a small copy. -/
theorem pieces_run (w : Nat) (ws : List Nat) (hw : ∀ v ∈ w :: ws, Width v) {src dst : addrmode} {sb db : Block}
    {rs : regset} {so d o : Ptrofs} {l : List Memval} {m : Mem}
    (loc : Here H fb xf o (smallCopy src dst (w :: ws) ++ c) (alternate (smallCopy src dst (w :: ws)) ++ ms))
    (len : list_length_z xf.fn_code ≤ POfs.max_unsigned) (pc : rs .PC = .Vptr fb o)
    (fn : Genv.find_funct_ptr ge fb = some (.Internal xf))
    (hs : Points ge rs src sb so) (hd : Points ge rs dst db d) (avs : avoids RCX src = true) (avd : avoids RCX dst = true)
    (bs : POfs.unsigned so + ((w :: ws).sum : Nat) ≤ POfs.max_unsigned)
    (bd : POfs.unsigned d + ((w :: ws).sum : Nat) ≤ POfs.max_unsigned)
    (load : Mem.loadbytes m sb (POfs.unsigned so) ((w :: ws).sum : Nat) = some l)
    (store : Mem.storebytes m db (POfs.unsigned d) l = some m')
    (sep : Clear sb db (POfs.unsigned so) (POfs.unsigned d) ((w :: ws).sum : Nat)) :
    ∃ rs', Plus (Raw.Step F H) ge (.State rs m) E0 (.State rs' m') ∧
      (∃ o', rs' .PC = .Vptr fb o' ∧ Here H fb xf o' c ms) ∧ ∀ r, data_preg r = true → r ≠ .IR RCX → rs' r = rs r := by
  induction ws generalizing w src dst rs so d o l m with
  | nil =>
    obtain ⟨step, done⟩ := piece_step (F := F) (hw w (.head _)) loc len pc fn hs.here hd.here avd load store
    exact ⟨_, plus_one _ step, done, fun r hr hc => after_other hr hc⟩
  | cons w' ws ih =>
    rw [List.sum_cons, Int.natCast_add] at bs bd load sep
    obtain ⟨l₁, m₁, l₂, h₁, h₂, h₃, h₄, sep₁, sep'⟩ := copy_split (by omega) (by omega) load store sep
    obtain ⟨step, o', pc', loc'⟩ := piece_step (F := F) (hw w (.head _)) loc len pc fn hs.here hd.here avd h₁ h₂
    have keep : ∀ s, s ≠ RCX → after rs (.IR s) = rs (.IR s) := fun s hs => after_other rfl fun e => hs (Preg.IR.inj e)
    have es := unsigned_step (o := so) (w := w) (by omega) (by omega)
    have ed := unsigned_step (o := d) (w := w) (by omega) (by omega)
    obtain ⟨rs', run, done, other⟩ := ih w' (fun v h => hw v (.tail _ h)) loc' pc'
      ((hs.shift w).keep (by rw [avoids_offset]; exact avs) keep)
      ((hd.shift w).keep (by rw [avoids_offset]; exact avd) keep)
      (by rw [avoids_offset]; exact avs) (by rw [avoids_offset]; exact avd)
      (by rw [es]; omega) (by rw [ed]; omega) (by rw [es]; exact h₃) (by rw [ed]; exact h₄) (by rw [es, ed]; exact sep')
    exact ⟨rs', plus_left' _ step run rfl, done, fun r hr hc => (other r hr hc).trans (after_other hr hc)⟩

theorem widths_sum (n : Nat) : (widths n).sum = n := by
  unfold widths
  simp only [List.sum_append, List.sum_replicate_nat]
  split <;> split <;> split <;> simp <;> omega

theorem widths_width (n : Nat) : ∀ w ∈ widths n, Width w := by
  intro w h
  unfold widths at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact .inl (List.eq_of_mem_replicate h)
  · split at h
    · exact .inr (.inl (List.mem_singleton.mp h))
    · cases h
  · split at h
    · exact .inr (.inr (.inl (List.mem_singleton.mp h)))
    · cases h
  · split at h
    · exact .inr (.inr (.inr (List.mem_singleton.mp h)))
    · cases h

/-! ## Runs of single instructions -/

/-- Registers and position after some code without marks. -/
structure Ran (F : Open.Meaning) (H : Raw.Marks) (ge : genv) (xf : Asm.Function) (fb : Block) (rs : regset) (m : Mem)
    (rs' : regset) (m' : Mem) (c : code) (ms : List Bool) : Prop where
  star : Star (Raw.Step F H) ge (.State rs m) E0 (.State rs' m')
  here : ∃ o, rs' .PC = .Vptr fb o ∧ Here H fb xf o c ms

theorem Here.run {i : Instruction} (loc : Here H fb xf o (i :: c) (false :: ms))
    (len : list_length_z xf.fn_code ≤ POfs.max_unsigned) (pc : rs .PC = .Vptr fb o)
    (fn : Genv.find_funct_ptr ge fb = some (.Internal xf)) (e : exec ge xf i rs m = .Next rs' m')
    (next : rs' .PC = Val.offset_ptr (rs .PC) POfs.one) :
    Raw.Step F H ge (.State rs m) E0 (.State rs' m') ∧ ∃ o', rs' .PC = .Vptr fb o' ∧ Here H fb xf o' c ms :=
  ⟨loc.step pc fn e, _, by rw [next, pc]; rfl, (loc.next len).1⟩

theorem Ran.trans {rs₁ rs₂ rs₃ : regset} {m₁ m₂ m₃ : Mem} {c₂ c₃ : code} {ms₂ ms₃ : List Bool}
    (h : Ran F H ge xf fb rs₁ m₁ rs₂ m₂ c₂ ms₂) (h' : Ran F H ge xf fb rs₂ m₂ rs₃ m₃ c₃ ms₃) :
    Ran F H ge xf fb rs₁ m₁ rs₃ m₃ c₃ ms₃ := ⟨star_trans _ h.star h'.star rfl, h'.here⟩

theorem Ran.next {i : Instruction} (h : Ran F H ge xf fb rs m rs' m' (i :: c) (false :: ms))
    (len : list_length_z xf.fn_code ≤ POfs.max_unsigned)
    (fn : Genv.find_funct_ptr ge fb = some (.Internal xf)) {rs₂ : regset} {m₂ : Mem}
    (e : exec ge xf i rs' m' = .Next rs₂ m₂) (next : rs₂ .PC = Val.offset_ptr (rs' .PC) POfs.one) :
    Ran F H ge xf fb rs m rs₂ m₂ c ms := by
  obtain ⟨o, pc, loc⟩ := h.here
  obtain ⟨step, here⟩ := loc.run (F := F) len pc fn e next
  exact ⟨star_right _ h.star step rfl, here⟩

/-! ## Large copies -/

/-- The address of an operand is loaded into a register. -/
theorem point_run {r : ireg} {a : BuiltinArg preg} {am : addrmode} {b : Block} {x : Ptrofs} (ha : addressOf a = some am)
    (loc : Here H fb xf o (point r a am ++ c) ((point r a am).map (fun _ => false) ++ ms))
    (len : list_length_z xf.fn_code ≤ POfs.max_unsigned) (pc : rs .PC = .Vptr fb o)
    (fn : Genv.find_funct_ptr ge fb = some (.Internal xf)) (h : Points ge rs am b x) :
    ∃ rs', Ran F H ge xf fb rs m rs' m c ms ∧ rs' (.IR r) = .Vptr b x ∧
      ∀ q, data_preg q = true → q ≠ .IR r → rs' q = rs q := by
  unfold point at loc
  by_cases e : a = .BA (.IR r)
  · subst e
    rw [if_pos rfl] at loc
    cases ha
    refine ⟨rs, ⟨.refl _, o, pc, loc⟩, ?_, fun _ _ _ => rfl⟩
    have := h.here
    rw [eval_linear, show I64.repr 0 = I64.zero from rfl] at this
    cases v : rs (.IR r) with
    | Vptr b' o' =>
      rw [v, addl_pointer, show POfs.add o' I64.zero = o' from POfs.add_zero _] at this
      exact this
    | _ => rw [v] at this; cases this
  · rw [if_neg e] at loc
    obtain ⟨step, here⟩ := loc.run (F := F) (i := .Pleaq r am) (rs' := nextinstr (Pregmap.set (.IR r) (eval_addrmode64 ge am rs) rs))
      (m := m) len pc fn rfl rfl
    refine ⟨_, ⟨star_one _ step, here⟩, ?_, fun q hq hr => (nextinstr_other _ _ hq).trans (Pregmap.gso _ _ _ _ hr)⟩
    exact ((nextinstr_other _ _ rfl).trans (Pregmap.gss ..)).trans h.here

/-- A string move after a copy that has left the pointers in RSI and RDI. -/
theorem Ran.move {i : Instruction} {w : Nat} {sb db : Block} {so d : Ptrofs} {l : List Memval} {rs₀ : regset} {m₀ : Mem}
    (h : Ran F H ge xf fb rs₀ m₀ rs m (i :: c) (false :: ms)) (hi : ∀ rs m, exec ge xf i rs m = stringMove rs m w 1 false)
    (len : list_length_z xf.fn_code ≤ POfs.max_unsigned)
    (fn : Genv.find_funct_ptr ge fb = some (.Internal xf)) (hs : rs (.IR RSI) = .Vptr sb so) (hd : rs (.IR RDI) = .Vptr db d)
    (bs : POfs.unsigned so + w ≤ POfs.max_unsigned) (bd : POfs.unsigned d + w ≤ POfs.max_unsigned)
    (load : Mem.loadbytes m sb (POfs.unsigned so) w = some l) (store : Mem.storebytes m db (POfs.unsigned d) l = some m')
    (sep : Clear sb db (POfs.unsigned so) (POfs.unsigned d) w) :
    ∃ rs', Ran F H ge xf fb rs₀ m₀ rs' m' c ms ∧ rs' (.IR RSI) = .Vptr sb (POfs.add so (POfs.repr w)) ∧
      rs' (.IR RDI) = .Vptr db (POfs.add d (POfs.repr w)) ∧
      ∀ r, data_preg r = true → r ≠ .IR RSI → r ≠ .IR RDI → rs' r = rs r := by
  obtain ⟨x, y, hm⟩ := moves_copy (n := 1) (w := w) (by omega) (by rw [Nat.mul_one]; exact bs) (by rw [Nat.mul_one]; exact bd)
    (by rw [Nat.mul_one]; exact sep) (by rw [Nat.mul_one]; exact load) store
  obtain ⟨rfl, rfl⟩ := moves_offsets hm
  rw [Nat.mul_one] at hm
  have e := hi rs m
  rw [stringMove, hs, hd, hm] at e
  exact ⟨_, h.next len fn e rfl, rfl, rfl,
    fun r hr h₁ h₂ => (nextinstr_other _ _ hr).trans ((Pregmap.gso _ _ _ _ h₁).trans (Pregmap.gso _ _ _ _ h₂))⟩

/-- The whole of a large copy. -/
theorem large_run {n : Nat} {s d : BuiltinArg preg} {sa da : addrmode} {sb db : Block} {x y : Ptrofs} {l : List Memval}
    (big : 32 < n) (ok : largeOk n sa da = true) (hs : addressOf s = some sa) (hd : addressOf d = some da)
    (loc : Here H fb xf o (largeCopy n s d sa da ++ c) ((largeCopy n s d sa da).map (fun _ => false) ++ ms))
    (len : list_length_z xf.fn_code ≤ POfs.max_unsigned) (pc : rs .PC = .Vptr fb o)
    (fn : Genv.find_funct_ptr ge fb = some (.Internal xf)) (ps : Points ge rs sa sb x) (pd : Points ge rs da db y)
    (bs : POfs.unsigned x + n ≤ POfs.max_unsigned) (bd : POfs.unsigned y + n ≤ POfs.max_unsigned)
    (load : Mem.loadbytes m sb (POfs.unsigned x) n = some l) (store : Mem.storebytes m db (POfs.unsigned y) l = some m')
    (sep : Clear sb db (POfs.unsigned x) (POfs.unsigned y) n) :
    ∃ rs', Plus (Raw.Step F H) ge (.State rs m) E0 (.State rs' m') ∧
      (∃ o', rs' .PC = .Vptr fb o' ∧ Here H fb xf o' c ms) ∧
      ∀ r, data_preg r = true → r ≠ .IR RCX → r ≠ .IR RSI → r ≠ .IR RDI → rs' r = rs r := by
  simp only [largeOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨small, av⟩, _⟩, _⟩ := ok
  unfold largeCopy at loc
  simp only [List.map_append, List.append_assoc, List.map_cons, List.cons_append] at loc
  -- the addresses
  obtain ⟨rs₁, run₁, si₁, keep₁⟩ := point_run (F := F) (m := m) hs loc len pc fn ps
  obtain ⟨o₁, pc₁, loc₁⟩ := run₁.here
  obtain ⟨rs₂, run₂, di₂, keep₂⟩ := point_run (F := F) (m := m) hd loc₁ len pc₁ fn
    (pd.keep av fun s hs => keep₁ _ rfl fun e => hs (Preg.IR.inj e))
  have si₂ := (keep₂ (.IR RSI) rfl (by simp)).trans si₁
  -- the count
  obtain ⟨o₂, pc₂, loc₂⟩ := run₂.here
  obtain ⟨step₃, here₃⟩ := loc₂.run (F := F) len pc₂ fn
    (rs' := nextinstr_nf (Pregmap.set (.IR RCX) (.Vint (I32.repr (n / 4 : Nat))) rs₂)) (m' := m) rfl rfl
  have plus₃ := star_plus_trans _ (run₁.trans run₂).star (plus_one _ step₃) rfl
  have keep₃ : ∀ r, data_preg r = true → r ≠ .IR RCX →
      nextinstr_nf (Pregmap.set (.IR RCX) (.Vint (I32.repr (n / 4 : Nat))) rs₂) r = rs₂ r := by
    intro r hr hc
    rw [nextinstr_nf_inv1 hr]
    exact Pregmap.gso _ _ _ _ hc
  have cx₃ : nextinstr_nf (Pregmap.set (.IR RCX) (.Vint (I32.repr (n / 4 : Nat))) rs₂) (.IR RCX) =
      .Vint (I32.repr (n / 4 : Nat)) := rfl
  generalize nextinstr_nf (Pregmap.set (.IR RCX) (.Vint (I32.repr (n / 4 : Nat))) rs₂) = rs₃ at plus₃ here₃ keep₃ cx₃
  have run₃ : Ran F H ge xf fb rs₃ m rs₃ m _ _ := ⟨.refl _, here₃⟩
  have si₃ := (keep₃ (.IR RSI) rfl (by simp)).trans si₂
  have di₃ := (keep₃ (.IR RDI) rfl (by simp)).trans di₂
  have count : (I32.repr (n / 4 : Nat)).toNat = n / 4 := by
    have h : I32.unsigned (I32.repr (n / 4 : Nat)) = (n / 4 : Nat) := I32.unsigned_repr _ (by omega) small
    unfold I32.unsigned at h
    omega
  -- the words
  have words : ∀ {l₁ : List Memval} {m₁ : Mem}, Mem.loadbytes m sb (POfs.unsigned x) (4 * (n / 4) : Nat) = some l₁ →
      Mem.storebytes m db (POfs.unsigned y) l₁ = some m₁ → Clear sb db (POfs.unsigned x) (POfs.unsigned y) (4 * (n / 4) : Nat) →
      ∃ rs₄, Ran F H ge xf fb rs₃ m rs₄ m₁
          ((if n % 4 ≥ 2 then [.Pmovsw] else []) ++ ((if n % 2 ≥ 1 then [.Pmovsb] else []) ++ c))
          ((if n % 4 ≥ 2 then [Instruction.Pmovsw] else []).map (fun _ => false) ++
            ((if n % 2 ≥ 1 then [Instruction.Pmovsb] else []).map (fun _ => false) ++ ms)) ∧
        rs₄ (.IR RSI) = .Vptr sb (POfs.add x (POfs.repr (4 * (n / 4) : Nat))) ∧
        rs₄ (.IR RDI) = .Vptr db (POfs.add y (POfs.repr (4 * (n / 4) : Nat))) ∧
        ∀ r, data_preg r = true → r ≠ .IR RCX → r ≠ .IR RSI → r ≠ .IR RDI → rs₄ r = rs₃ r := by
    intro l₁ m₁ load₁ store₁ sep₁
    obtain ⟨u, v, hm⟩ := moves_copy (n := n / 4) (w := 4) (by omega)
      (show POfs.unsigned x + (4 * (n / 4) : Nat) ≤ POfs.max_unsigned by omega)
      (show POfs.unsigned y + (4 * (n / 4) : Nat) ≤ POfs.max_unsigned by omega) sep₁ load₁ store₁
    obtain ⟨rfl, rfl⟩ := moves_offsets hm
    have e : exec ge xf .Prep_movsl rs₃ m = repMovsl rs₃ m := rfl
    simp only [repMovsl, cx₃, count, stringMove, si₃, di₃, hm] at e
    exact ⟨_, run₃.next len fn e rfl, rfl, rfl, fun r hr hc h₁ h₂ => (nextinstr_other _ _ hr).trans
      ((Pregmap.gso _ _ _ _ hc).trans ((Pregmap.gso _ _ _ _ h₁).trans (Pregmap.gso _ _ _ _ h₂)))⟩
  have keep : ∀ r, data_preg r = true → r ≠ .IR RCX → r ≠ .IR RSI → r ≠ .IR RDI → rs₃ r = rs r :=
    fun r hr hc h₁ h₂ => (keep₃ r hr hc).trans ((keep₂ r hr h₂).trans (keep₁ r hr h₁))
  -- the rest
  have cases4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have es : POfs.unsigned (POfs.add x (POfs.repr (4 * (n / 4) : Nat))) = POfs.unsigned x + (4 * (n / 4) : Nat) :=
    unsigned_step (by omega) (by omega)
  have ed : POfs.unsigned (POfs.add y (POfs.repr (4 * (n / 4) : Nat))) = POfs.unsigned y + (4 * (n / 4) : Nat) :=
    unsigned_step (by omega) (by omega)
  rcases cases4 with r | r | r | r
  · have whole : 4 * (n / 4) = n := by omega
    rw [whole] at words
    obtain ⟨rs₄, run₄, _, _, keep₄⟩ := words load store sep
    rw [if_neg (by omega), if_neg (by omega)] at run₄
    exact ⟨rs₄, plus_star_trans _ plus₃ run₄.star rfl, run₄.here, fun r hr hc h₁ h₂ => (keep₄ r hr hc h₁ h₂).trans (keep r hr hc h₁ h₂)⟩
  · have whole : (n : Int) = (4 * (n / 4) : Nat) + 1 := by omega
    rw [whole] at load sep
    obtain ⟨l₁, m₁, l₂, h₁, h₂, h₃, h₄, sep₁, sep'⟩ := copy_split (by omega) (by omega) load store sep
    obtain ⟨rs₄, run₄, si₄, di₄, keep₄⟩ := words h₁ h₂ sep₁
    rw [if_neg (by omega), if_pos (by omega)] at run₄
    obtain ⟨rs₅, run₅, _, _, keep₅⟩ := Ran.move (w := 1) run₄ (fun _ _ => rfl) len fn si₄ di₄ (by rw [es]; omega) (by rw [ed]; omega)
      (by rw [es]; exact h₃) (by rw [ed]; exact h₄) (by rw [es, ed]; exact sep')
    exact ⟨rs₅, plus_star_trans _ plus₃ run₅.star rfl, run₅.here, fun r hr hc h₁ h₂ => (keep₅ r hr h₁ h₂).trans ((keep₄ r hr hc h₁ h₂).trans (keep r hr hc h₁ h₂))⟩
  · have whole : (n : Int) = (4 * (n / 4) : Nat) + 2 := by omega
    rw [whole] at load sep
    obtain ⟨l₁, m₁, l₂, h₁, h₂, h₃, h₄, sep₁, sep'⟩ := copy_split (by omega) (by omega) load store sep
    obtain ⟨rs₄, run₄, si₄, di₄, keep₄⟩ := words h₁ h₂ sep₁
    rw [if_pos (by omega), if_neg (by omega)] at run₄
    obtain ⟨rs₅, run₅, _, _, keep₅⟩ := Ran.move (w := 2) run₄ (fun _ _ => rfl) len fn si₄ di₄ (by rw [es]; omega) (by rw [ed]; omega)
      (by rw [es]; exact h₃) (by rw [ed]; exact h₄) (by rw [es, ed]; exact sep')
    exact ⟨rs₅, plus_star_trans _ plus₃ run₅.star rfl, run₅.here, fun r hr hc h₁ h₂ => (keep₅ r hr h₁ h₂).trans ((keep₄ r hr hc h₁ h₂).trans (keep r hr hc h₁ h₂))⟩
  · have whole : (n : Int) = (4 * (n / 4) : Nat) + 3 := by omega
    rw [whole] at load sep
    obtain ⟨l₁, m₁, l₂, h₁, h₂, h₃, h₄, sep₁, sep'⟩ := copy_split (by omega) (by omega) load store sep
    obtain ⟨rs₄, run₄, si₄, di₄, keep₄⟩ := words h₁ h₂ sep₁
    rw [if_pos (by omega), if_pos (by omega)] at run₄
    rw [← es] at h₃
    rw [← ed] at h₄
    rw [← es, ← ed] at sep'
    obtain ⟨l₃, m₃, l₄, g₁, g₂, g₃, g₄, sep₃, sep₂⟩ := copy_split (w := 2) (n := 1) (by omega) (by omega) h₃ h₄ sep'
    obtain ⟨rs₅, run₅, si₅, di₅, keep₅⟩ := Ran.move (w := 2) run₄ (fun _ _ => rfl) len fn si₄ di₄ (by rw [es]; omega) (by rw [ed]; omega)
      g₁ g₂ sep₃
    have fs := unsigned_step (o := POfs.add x (POfs.repr (4 * (n / 4) : Nat))) (w := (2 : Nat)) (by omega) (by rw [es]; omega)
    have fd := unsigned_step (o := POfs.add y (POfs.repr (4 * (n / 4) : Nat))) (w := (2 : Nat)) (by omega) (by rw [ed]; omega)
    obtain ⟨rs₆, run₆, _, _, keep₆⟩ := Ran.move (w := 1) run₅ (fun _ _ => rfl) len fn si₅ di₅ (by rw [fs, es]; omega)
      (by rw [fd, ed]; omega) (by rw [fs]; exact g₃) (by rw [fd]; exact g₄) (by rw [fs, fd]; exact sep₂)
    exact ⟨rs₆, plus_star_trans _ plus₃ run₆.star rfl, run₆.here, fun r hr hc h₁ h₂ => (keep₆ r hr h₁ h₂).trans ((keep₅ r hr h₁ h₂).trans
      ((keep₄ r hr hc h₁ h₂).trans (keep r hr hc h₁ h₂)))⟩

/-! ## Square roots and byte swaps -/

theorem sqrt_inject {j : Meminj} {v w r : Val} (h : Val.inject j v w)
    (e : builtin_function_sem (.BI_standard .BI_fsqrt) [v] = some r) : Val.inject j r (sqrt64 w) := by
  cases Option.some.inj e
  cases h <;> first | exact .inject_float _ | exact .val_inject_undef _

theorem swap32_inject {j : Meminj} {v w r : Val} (h : Val.inject j v w)
    (e : builtin_function_sem (.BI_standard .BI_i32_bswap) [v] = some r) : Val.inject j r (swap32 w) := by
  cases Option.some.inj e
  cases h <;> first | exact .inject_int _ | exact .val_inject_undef _

theorem swap64_inject {j : Meminj} {v w r : Val} (h : Val.inject j v w)
    (e : builtin_function_sem (.BI_standard .BI_i64_bswap) [v] = some r) : Val.inject j r (swap64 w) := by
  cases Option.some.inj e
  cases h <;> first | exact .inject_long _ | exact .val_inject_undef _

/-- A move if the registers differ, and an instruction that works on the result. -/
theorem swap_run {r a : ireg} {i : Instruction} {f : Val → Val}
    (hi : ∀ rs m, exec ge xf i rs m = .Next (nextinstr (Pregmap.set (.IR r) (f (rs (.IR r))) rs)) m)
    (loc : Here H fb xf o (moveTo r a ++ [i] ++ c) ((moveTo r a ++ [i]).map (fun _ => false) ++ ms))
    (len : list_length_z xf.fn_code ≤ POfs.max_unsigned) (pc : rs .PC = .Vptr fb o)
    (fn : Genv.find_funct_ptr ge fb = some (.Internal xf)) :
    ∃ rs', Plus (Raw.Step F H) ge (.State rs m) E0 (.State rs' m) ∧
      (∃ o', rs' .PC = .Vptr fb o' ∧ Here H fb xf o' c ms) ∧ rs' (.IR r) = f (rs (.IR a)) ∧
      ∀ q, data_preg q = true → q ≠ .IR r → rs' q = rs q := by
  unfold moveTo at loc
  by_cases e : a = r
  · subst e
    rw [if_neg (by simp)] at loc
    obtain ⟨step, here⟩ := loc.run (F := F) (m := m) len pc fn (hi rs m) rfl
    exact ⟨_, plus_one _ step, here, (nextinstr_other _ _ rfl).trans (Pregmap.gss ..),
      fun q hq hr => (nextinstr_other _ _ hq).trans (Pregmap.gso _ _ _ _ hr)⟩
  · rw [if_pos e] at loc
    obtain ⟨step₁, o₁, pc₁, loc₁⟩ := loc.run (F := F) (m := m) (rs' := nextinstr (Pregmap.set (.IR r) (rs (.IR a)) rs))
      len pc fn rfl rfl
    have v : nextinstr (Pregmap.set (.IR r) (rs (.IR a)) rs) (.IR r) = rs (.IR a) :=
      (nextinstr_other _ _ rfl).trans (Pregmap.gss ..)
    obtain ⟨step, here⟩ := loc₁.run (F := F) (m := m) len pc₁ fn (hi _ m) rfl
    refine ⟨_, plus_left' _ step₁ (plus_one _ step) rfl, here,
      ((nextinstr_other _ _ rfl).trans (Pregmap.gss ..)).trans (congrArg f v),
      fun q hq hr => ((nextinstr_other _ _ hq).trans (Pregmap.gso _ _ _ _ hr)).trans
        ((nextinstr_other _ _ hq).trans (Pregmap.gso _ _ _ _ hr))⟩

/-! ## Accesses to volatile objects -/

private theorem loadv_bool (m : Mem) (a : Val) :
    Mem.loadv .Mbool m a = (Mem.loadv .Mint8unsigned m a).map Val.norm_bool := by
  cases a with
  | Vptr b o =>
    simp only [Mem.loadv, show size_chunk .Mbool = size_chunk .Mint8unsigned from rfl]
    split
    · exact Mem.load_bool_int8_unsigned ..
    · rfl
  | _ => rfl

private theorem storev_same {ch ch' : MemoryChunk} (hs : size_chunk ch = size_chunk ch') (m : Mem) (a v : Val)
    (h : ∀ b o, Mem.store ch m b o v = Mem.store ch' m b o v) : Mem.storev ch m a v = Mem.storev ch' m a v := by
  cases a with
  | Vptr b o => simp only [Mem.storev, hs, h]
  | _ => rfl

theorem load_run {ch : MemoryChunk} {r : preg} {a : addrmode} {i : Instruction} (h : loadOf ch r a = some i)
    {b : Block} (ha : eval_addrmode ge a rs = .Vptr b o) {v : Val} (load : Mem.loadv ch m (.Vptr b o) = some v) :
    ∃ v', exec ge xf i rs m = .Next (nextinstr_nf (Pregmap.set r v' rs)) m ∧ Val.lessdef v v' ∧ data_preg r = true := by
  unfold loadOf at h
  split at h <;> cases h
  · rw [loadv_bool] at load
    obtain ⟨w, load', rfl⟩ := Option.map_eq_some_iff.mp load
    refine ⟨w, ?_, ?_, rfl⟩
    · change exec_load ge .Mint8unsigned m _ rs _ = _
      rw [exec_load, ha, load']
    · cases w <;> simp only [Val.norm_bool] <;> first | exact .lessdef_refl _ | (split <;> first | exact .lessdef_refl _ | exact .lessdef_undef _) | exact .lessdef_undef _
  all_goals
    refine ⟨v, ?_, .lessdef_refl _, rfl⟩
    change exec_load ge _ m _ rs _ = _
    rw [exec_load, ha, load]

theorem store_run {ch : MemoryChunk} {r : preg} {a : addrmode} {i : Instruction} (h : storeOf ch r a = some i)
    {b : Block} (ha : eval_addrmode ge a rs = .Vptr b o) (store : Mem.storev ch m (.Vptr b o) (rs r) = some m') :
    exec ge xf i rs m = .Next (nextinstr_nf rs) m' := by
  unfold storeOf at h
  split at h <;> cases h
  all_goals
    change exec_store ge _ m _ rs _ [] = _
    rw [exec_store, ha]
  case h_1 => rw [← storev_same (ch := .Mbool) (ch' := .Mint8unsigned) rfl _ _ _ fun _ _ => Mem.store_bool_unsigned_8 .., store]; rfl
  case h_2 => rw [← storev_same (ch := .Mint8signed) (ch' := .Mint8unsigned) rfl _ _ _ fun _ _ => Mem.store_signed_unsigned_8 .., store]; rfl
  case h_4 => rw [← storev_same (ch := .Mint16signed) (ch' := .Mint16unsigned) rfl _ _ _ fun _ _ => Mem.store_signed_unsigned_16 .., store]; rfl
  all_goals rw [store]; rfl

/-! ## All builtins -/

section
variable {p : Mach.program} {xp : Asm.program} {j : Meminj} {bound stk : Block} {size δ : Int} {b₀ : Block}
    {mrs : Mach.regset}

theorem mapped_one {A : Type} {f : mreg → A} {a : BuiltinArg mreg} {x : A} (h : map_builtin_arg f a = .BA x) :
    ∃ r, a = .BA r ∧ f r = x := by
  cases a <;> cases h
  exact ⟨_, rfl, rfl⟩

theorem mapped_single {A : Type} {f : mreg → A} {l : List (BuiltinArg mreg)} {x : A}
    (h : l.map (map_builtin_arg f) = [.BA x]) : ∃ r, l = [.BA r] ∧ f r = x := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · cases h
  · obtain ⟨r, rfl, hr⟩ := mapped_one (List.cons.inj h).1
    exact ⟨r, rfl, hr⟩
  · cases (List.cons.inj h).2

theorem mapped_two {A : Type} {f : mreg → A} {l : List (BuiltinArg mreg)} {a : BuiltinArg A} {x : A}
    (h : l.map (map_builtin_arg f) = [a, .BA x]) : ∃ b r, l = [b, .BA r] ∧ a = map_builtin_arg f b ∧ x = f r := by
  rcases l with _ | ⟨b, l⟩
  · cases h
  · obtain ⟨r, rfl, hr⟩ := mapped_single (List.cons.inj h).2
    exact ⟨b, r, rfl, (List.cons.inj h).1.symm, hr.symm⟩

theorem mapped_result {A : Type} {f : mreg → A} {a : BuiltinRes mreg} {x : A} (h : map_builtin_res f a = .BR x) :
    ∃ r, a = .BR r ∧ f r = x := by
  cases a <;> cases h
  exact ⟨_, rfl, rfl⟩

theorem known_call [ExternalCalls] {name : String} {sg : Signature} {f : builtin_function} {ge : Senv.T} {vs : List Val}
    {t : Trace} {v : Val} (h : lookup_builtin_function name sg = some f)
    (call : external_call (.EF_builtin name sg) ge vs m t v m') :
    t = E0 ∧ m' = m ∧ builtin_function_sem f vs = some v := by
  have call : builtin_or_external_sem name sg ge vs m t v m' := call
  unfold builtin_or_external_sem at call
  rw [h] at call
  cases call with
  | intro _ _ hsem => exact ⟨rfl, rfl, hsem⟩

/-- **The code of a builtin does what the builtin does.** -/
theorem At.builtin [Mode] [ExternalCalls] (link : Linked p H xp) {ef : ExternalFunction} {args : List (BuiltinArg mreg)}
    {res : BuiltinRes mreg} {vs : List Val} {t : Trace} {v : Val}
    (cov : Within p (.Pbuiltin ef (args.map (map_builtin_arg preg_of)) (map_builtin_res preg_of res)))
    (loc : At H (Genv.globalenv xp) xf fb rs
      (.Pbuiltin ef (args.map (map_builtin_arg preg_of)) (map_builtin_res preg_of res) :: k))
    (sh : Shared (Genv.globalenv p).genv_next stk size j m tm) (regs : Related j mrs (rs ∘ preg_of))
    (sp : rs (.IR RSP) = .Vptr stk (POfs.repr δ)) (frame : j b₀ = some (stk, δ))
    (hargs : EvalBuiltinArgs (Genv.to_senv (Genv.globalenv p)) mrs (.Vptr b₀ POfs.zero) m args vs)
    (call : external_call ef (Genv.to_senv (Genv.globalenv p)) vs m t v m') :
    ∃ rs' tm', t = E0 ∧ Plus (Raw.Step F H) (Genv.globalenv xp) (.State rs tm) E0 (.State rs' tm') ∧
      At H (Genv.globalenv xp) xf fb rs' k ∧ Shared (Genv.globalenv p).genv_next stk size j m' tm' ∧
      (∀ lo, Kept stk lo j j m m' tm tm') ∧
      Related j (Mach.set_res res v (Mach.undef_regs (destroyed_by_builtin ef) mrs)) (rs' ∘ preg_of) ∧
      rs' (.IR RSP) = rs (.IR RSP) := by
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.mp cov.1
  obtain ⟨fn, len, o, pc, loc⟩ := loc
  have code : Static.group (.Pbuiltin ef (args.map (map_builtin_arg preg_of)) (map_builtin_res preg_of res)) = c := by
    show (inline _ _ _).getD _ = c
    rw [e]
    rfl
  have not_sp : ∀ {r : mreg} {i : ireg}, preg_of r = .IR i → Preg.IR RSP ≠ .IR i :=
    fun h e => preg_of_not_SP _ (h.trans e.symm)
  rw [expandCode_cons, expandMarks_cons, code] at loc
  unfold inline at e
  split at e
  · next sz al d' s' ea er =>
    -- a copy
    obtain ⟨d, s, rfl, rfl, rfl⟩ : ∃ d s, args = [d, s] ∧ d' = map_builtin_arg preg_of d ∧ s' = map_builtin_arg preg_of s := by
      match args, ea with
      | [d, s], ea => cases ea; exact ⟨d, s, rfl, rfl, rfl⟩
    have er : res = .BR_none := by cases res <;> first | rfl | cases er
    subst er
    split at e <;> try contradiction
    next sa da hs hd =>
    split at e <;> try contradiction
    next pos =>
    have nat : ((sz.toNat : Nat) : Int) = sz := Int.toNat_of_nonneg (by omega)
    have call : ExtcallMemcpySem sz al _ vs m t v m' := call
    cases call with
    | intro bdst odst bsrc osrc _ bytes _ _ _ _ _ _ hsep hl hw =>
    cases hargs with
    | cons ed hargs =>
    cases hargs with
    | cons es _ =>
    obtain ⟨bs, δs, js, ps⟩ := address_points link hs es regs sp frame sh.globals
    obtain ⟨bd, δd, jd, pd⟩ := address_points link hd ed regs sp frame sh.globals
    have rs_ := Mem.loadbytes_range_perm _ _ _ _ _ hl
    have rd_ := Mem.storebytes_range_perm _ _ _ _ _ hw
    have length : (bytes.length : Int) = sz := by
      have := Mem.loadbytes_length _ _ _ _ _ hl
      omega
    rw [length] at rd_
    have as := Mem.address_inject sh.inj (rs_ _ ⟨Int.le_refl _, by omega⟩) js
    have ad := Mem.address_inject sh.inj (rd_ _ ⟨Int.le_refl _, by omega⟩) jd
    obtain ⟨bytes', load, same⟩ := Mem.loadbytes_inject sh.inj hl js
    obtain ⟨tm', store, sh', kept⟩ := sh.storebytes hw jd same
    have sep : Clear bs bd (POfs.unsigned osrc + δs) (POfs.unsigned odst + δd) sz :=
      Mem.disjoint_or_equal_inject sh.inj js jd
        (fun x hx => Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ (rs_ x hx) (by constructor)))
        (fun x hx => Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ (rd_ x hx) (by constructor)))
        (by omega) hsep
    have ws := sh.wide _ _ _ _ (Mem.perm_inject js sh.inj (rs_ (POfs.unsigned osrc + sz - 1) ⟨by omega, by omega⟩))
    have wd := sh.wide _ _ _ _ (Mem.perm_inject jd sh.inj (rd_ (POfs.unsigned odst + sz - 1) ⟨by omega, by omega⟩))
    rw [← as] at load sep
    rw [← ad] at store sep
    rw [← nat] at load sep
    split at e
    · next le =>
      split at e <;> try contradiction
      next av =>
      simp only [Bool.and_eq_true] at av
      cases e
      have ms : marksOf (.Pbuiltin (.EF_memcpy sz al) ([d, s].map (map_builtin_arg preg_of)) (map_builtin_res preg_of .BR_none)) =
          alternate (smallCopy sa da (widths sz.toNat)) := by
        unfold marksOf
        dsimp only
        rw [if_pos (show small (.EF_memcpy sz al) = true from decide_eq_true le), code]
      rw [ms] at loc
      have sum := widths_sum sz.toNat
      have valid := widths_width sz.toNat
      cases ew : widths sz.toNat with
      | nil =>
        rw [ew] at sum
        simp at sum
        omega
      | cons w ws' =>
        rw [ew] at sum valid loc
        rw [← sum] at load sep
        obtain ⟨rs', run, here, other⟩ := pieces_run (F := F) w ws' valid loc len pc fn ps pd av.1 av.2
          (by rw [sum, as]; omega) (by rw [sum, ad]; omega) load store sep
        refine ⟨rs', tm', rfl, run, ⟨fn, len, here⟩, sh', kept, ?_, other _ rfl (by simp)⟩
        refine regs.undef fun r hr hn => other r hr ?_
        rw [destroyed_by_builtin, if_pos le] at hn
        exact hn.1
    · next gt =>
      split at e <;> try contradiction
      next ok =>
      cases e
      have ms : marksOf (.Pbuiltin (.EF_memcpy sz al) ([d, s].map (map_builtin_arg preg_of)) (map_builtin_res preg_of .BR_none)) =
          (largeCopy sz.toNat (map_builtin_arg preg_of s) (map_builtin_arg preg_of d) sa da).map fun _ => false := by
        unfold marksOf
        dsimp only
        rw [if_neg (show ¬small (.EF_memcpy sz al) = true from fun h => gt (of_decide_eq_true h)), code]
      rw [ms] at loc
      obtain ⟨rs', run, here, other⟩ := large_run (F := F) (by omega) ok hs hd loc len pc fn ps pd
        (by rw [as]; omega) (by rw [ad]; omega) load store sep
      refine ⟨rs', tm', rfl, run, ⟨fn, len, here⟩, sh', kept, ?_, other _ rfl (by simp) (by simp) (by simp)⟩
      refine regs.undef fun r hr hn => ?_
      rw [destroyed_by_builtin, if_neg gt] at hn
      exact other r hr hn.1 hn.2.1 hn.2.2
  · next name sg a' r' ea er =>
    -- a square root
    obtain ⟨a, rfl, ha⟩ : ∃ a, args = [.BA a] ∧ preg_of a = .FR a' := mapped_single ea
    obtain ⟨r, rfl, hr⟩ := mapped_result er
    split at e <;> try contradiction
    next look =>
    split at e <;> try contradiction
    cases e
    obtain ⟨rfl, rfl, sem⟩ := known_call look call
    cases hargs with
    | cons ev hargs =>
    cases hargs
    cases ev
    have hv := sqrt_inject (regs a) sem
    change Val.inject j v (sqrt64 (rs (preg_of a))) at hv
    rw [ha] at hv
    have ms : marksOf (.Pbuiltin (.EF_builtin name sg) ([.BA a].map (map_builtin_arg preg_of)) (map_builtin_res preg_of (.BR r))) =
        [false] := by
      unfold marksOf
      dsimp only
      rw [if_neg (by simp [small]), code]
      rfl
    rw [ms] at loc
    obtain ⟨step, here⟩ := loc.run (F := F) (m := tm) (rs' := nextinstr (Pregmap.set (.FR r') (sqrt64 (rs (.FR a'))) rs)) len pc fn rfl rfl
    refine ⟨_, tm, rfl, plus_one _ step, ⟨fn, len, here⟩, sh, fun _ => .refl, ?_, ?_⟩
    · refine regs.result hv (Val.lessdef_same _ _ ?_) fun q hq hn _ => ?_
      · rw [hr]
        exact ((nextinstr_other _ _ rfl).trans (Pregmap.gss ..)).symm
      · exact (nextinstr_other _ _ hq).trans (Pregmap.gso _ _ _ _ (hr ▸ hn))
    · rfl
  · next name sg a' r' ea er =>
    -- a byte swap
    obtain ⟨a, rfl, ha⟩ : ∃ a, args = [.BA a] ∧ preg_of a = .IR a' := mapped_single ea
    obtain ⟨r, rfl, hr⟩ := mapped_result er
    have ms : marksOf (.Pbuiltin (.EF_builtin name sg) ([.BA a].map (map_builtin_arg preg_of)) (map_builtin_res preg_of (.BR r))) =
        c.map fun _ => false := by
      unfold marksOf
      dsimp only
      rw [if_neg (by simp [small]), code]
    rw [ms] at loc
    have done : ∀ {f : Val → Val} {i : Instruction}, c = moveTo r' a' ++ [i] →
        (∀ rs m, exec (Genv.globalenv xp) xf i rs m = .Next (nextinstr (Pregmap.set (.IR r') (f (rs (.IR r'))) rs)) m) →
        Val.inject j v (f (rs (.IR a'))) → t = E0 → m' = m →
        ∃ rs' tm', t = E0 ∧ Plus (Raw.Step F H) (Genv.globalenv xp) (.State rs tm) E0 (.State rs' tm') ∧
          At H (Genv.globalenv xp) xf fb rs' k ∧ Shared (Genv.globalenv p).genv_next stk size j m' tm' ∧
          (∀ lo, Kept stk lo j j m m' tm tm') ∧
          Related j (Mach.set_res (.BR r) v (Mach.undef_regs (destroyed_by_builtin (.EF_builtin name sg)) mrs)) (rs' ∘ preg_of) ∧
          rs' (.IR RSP) = rs (.IR RSP) := by
      rintro f i rfl hi hv rfl rfl
      obtain ⟨rs', run, here, val, other⟩ := swap_run (F := F) (m := tm) hi loc len pc fn
      exact ⟨rs', tm, rfl, run, ⟨fn, len, here⟩, sh, fun _ => .refl,
        regs.result hv (hr ▸ Val.lessdef_same _ _ val.symm) fun q hq hn _ => other q hq (hr ▸ hn), other _ rfl (not_sp hr)⟩
    have eval : ∀ {f : Val → Val}, vs = [mrs a] ∧ Val.inject j (mrs a) (rs (.IR a')) := by
      intro _
      have hv : Val.inject j (mrs a) (rs (preg_of a)) := regs a
      rw [ha] at hv
      cases hargs with
      | cons ev hargs =>
      cases hargs
      cases ev
      exact ⟨rfl, hv⟩
    obtain ⟨rfl, hv⟩ := eval (f := id)
    split at e <;> try contradiction
    · next look =>
      split at e <;> try contradiction
      cases e
      obtain ⟨ht, hm, sem⟩ := known_call look call
      exact done rfl (fun _ _ => rfl) (swap32_inject hv sem) ht hm
    · next look =>
      split at e <;> try contradiction
      cases e
      obtain ⟨ht, hm, sem⟩ := known_call look call
      exact done rfl (fun _ _ => rfl) (swap64_inject hv sem) ht hm
  · next ch a' r' ea er =>
    -- a volatile load
    obtain ⟨a, rfl, rfl⟩ : ∃ a, args = [a] ∧ a' = map_builtin_arg preg_of a := by
      match args, ea with
      | [a], ea => cases ea; exact ⟨a, rfl, rfl⟩
    obtain ⟨r, rfl, rfl⟩ := mapped_result er
    split at e <;> try contradiction
    next am ha =>
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp e
    have ms : marksOf (.Pbuiltin (.EF_vload ch) ([a].map (map_builtin_arg preg_of)) (map_builtin_res preg_of (.BR r))) = [false] := by
      unfold marksOf
      dsimp only
      rw [if_neg (by simp [small]), code]
      rfl
    rw [ms] at loc
    have call : VolatileLoadSem ch _ vs m t v m' := call
    cases call with
    | intro b o _ _ _ h =>
    cases hargs with
    | cons ev hargs =>
    cases hargs
    obtain ⟨b', d, hj, pt⟩ := address_points link ha ev regs sp frame sh.globals
    cases h with
    | volatile_load_vol _ _ _ vol => exact absurd ((cov.2 rfl b).symm.trans vol) (by decide)
    | volatile_load_nonvol _ _ load =>
    obtain ⟨w, load', hw⟩ := Mem.loadv_inject sh.inj load (.inject_ptr _ _ _ _ _ hj rfl)
    obtain ⟨w', run, less, data⟩ := load_run (xf := xf) hi pt.here load'
    have pc' : nextinstr_nf (Pregmap.set (preg_of r) w' rs) .PC = Val.offset_ptr (rs .PC) POfs.one :=
      congrArg (Val.offset_ptr · POfs.one) (Pregmap.gso _ _ _ _ fun e => by rw [← e] at data; cases data)
    obtain ⟨step, here⟩ := loc.run (F := F) len pc fn run pc'
    have other : ∀ q, data_preg q = true → q ≠ preg_of r → nextinstr_nf (Pregmap.set (preg_of r) w' rs) q = rs q :=
      fun q hq hn => (nextinstr_nf_inv1 hq).trans (Pregmap.gso _ _ _ _ hn)
    refine ⟨_, tm, rfl, plus_one _ step, ⟨fn, len, here⟩, sh, fun _ => .refl, ?_, ?_⟩
    · refine regs.result hw ?_ fun q hq hn _ => other q hq hn
      rw [nextinstr_nf_inv1 data, show Pregmap.set (preg_of r) w' rs (preg_of r) = w' from Pregmap.gss ..]
      exact less
    · exact other _ rfl (preg_of_not_SP r).symm
  · next ch a' s' ea er =>
    -- a volatile store
    obtain ⟨a, s, rfl, rfl, rfl⟩ := mapped_two ea
    have er : res = .BR_none := by cases res <;> first | rfl | cases er
    subst er
    split at e <;> try contradiction
    next am ha =>
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp e
    have ms : marksOf (.Pbuiltin (.EF_vstore ch) ([a, .BA s].map (map_builtin_arg preg_of)) (map_builtin_res preg_of .BR_none)) = [false] := by
      unfold marksOf
      dsimp only
      rw [if_neg (by simp [small]), code]
      rfl
    rw [ms] at loc
    have call : VolatileStoreSem ch _ vs m t v m' := call
    cases call with
    | intro b o _ _ _ _ h =>
    cases hargs with
    | cons ev hargs =>
    cases hargs with
    | cons es hargs =>
    cases hargs
    cases es
    obtain ⟨b', d, hj, pt⟩ := address_points link ha ev regs sp frame sh.globals
    cases h with
    | volatile_store_vol _ _ _ vol => exact absurd ((cov.2 rfl b).symm.trans vol) (by decide)
    | volatile_store_nonvol _ _ _ store =>
    obtain ⟨tm', store', sh', kept⟩ := sh.store store (.inject_ptr _ _ _ _ _ hj rfl) (regs s)
    obtain ⟨step, here⟩ := loc.run (F := F) len pc fn (store_run (xf := xf) hi pt.here store') rfl
    exact ⟨_, tm', rfl, plus_one _ step, ⟨fn, len, here⟩, sh', kept, regs.undef fun q hq _ => nextinstr_nf_inv1 hq,
      nextinstr_nf_inv1 rfl⟩
  · contradiction
end

end LCC.AsmexpandProof.Static
