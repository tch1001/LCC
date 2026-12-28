/- Volatile accesses on the machine.

   In CompCert an access through a volatile lvalue is an event if its block
   is a global variable declared volatile, and an ordinary load or store
   otherwise. The machine has only memory. So the code of a volatile access is
   a load or a store (two for a 64-bit integer), and it is correct for programs in which no global
   variable is volatile (`Calm`): the accesses then go to local variables and
   to other memory through pointers, and none is an event. -/
import LCC.ARM.Machine.Jumps
import LCC.ARM.Events

namespace LCC.ARM.A32
open Asm Preg
open Expanded (Regs)

variable {A : Place} {Z : Zones} {cfg : Config} {rs rs₁ rs₂ : Regset} {r : Regs} {m m' : Mem} {s : MState} {l : List Item}
  {ge : Genv Asm.Fundef} {i : Instruction} {t : Target} {v : Val} {ext : ExternalCall}

/-- No block is a volatile variable. -/
def Calm (ge : Genv Asm.Fundef) : Prop := ∀ b, ge.toSenv.volatile b = false

/-- No global variable is declared volatile. -/
def calm (ge : Genv Asm.Fundef) : Bool :=
  (PTree.elements ge.defs).all fun x => match x.2 with
    | .Gvar v => !v.gvar_volatile
    | _ => true

theorem calm_ok (h : calm ge = true) : Calm ge := by
  intro b
  show Genv.block_is_volatile ge b = false
  unfold Genv.block_is_volatile
  split
  · next v e =>
    have := List.all_eq_true.mp h (b, .Gvar v) (PTree.elements_correct _ _ _ e)
    simpa using this
  · rfl

/-- A builtin that is left in the code. -/
def isBuiltin : Instruction → Bool
  | .Pbuiltin .. => true
  | _ => false

/-- Volatile accesses mean what `Events` says. -/
structure Ordinary (cfg : Config) (ext : ExternalCall) : Prop where
  load : ∀ c, ext (.EF_vload c) = Events.vload cfg c
  store : ∀ c, ext (.EF_vstore c) = Events.vstore cfg c

theorem Ordinary.of (cfg : Config) (calls : Calls) : Ordinary cfg (Events.external_call cfg calls) := ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## Registers that a step leaves undefined -/

/-- A machine state stands for every state with fewer defined registers. -/
theorem Core.weaken (h : Core A rs₁ s) (le : ∀ q, q ≠ .PC → rs₂ q = rs₁ q ∨ rs₂ q = .Vundef) : Core A rs₂ s := by
  refine ⟨fun i => ?_, fun f => ?_, fun c => ?_⟩
  · rcases le (.IR i) (by simp) with e | e <;> rw [e]
    · exact h.x i
    · trivial
  · rcases le (.FR f) (by simp) with e | e <;> rw [e]
    · exact h.d f
    · trivial
  · rcases le (.CR c) (by simp) with e | e <;> rw [e]
    · exact h.flags c
    · exact .undef _

theorem Fits.weaken (h : Fits A Z t i l s ⟨.of rs₁, m⟩) (le : ∀ q, q ≠ .PC → rs₂ q = rs₁ q ∨ rs₂ q = .Vundef) :
    Fits A Z t i l s ⟨.of rs₂, m⟩ := by
  obtain ⟨s', run, st, pc⟩ := h
  exact ⟨s', run, ⟨(Core.weaken st.regs.core le).of, st.mem, st.layout⟩, pc⟩

/-- After a builtin that sets `p`, against an instruction that sets `p`. -/
theorem set_le (p : Preg) (v : Val) (rs : Regset) (q : Preg) (hq : q ≠ .PC) :
    nextinstr_nf (set (undef_regs [.IR .IR14] rs) p v) q = nextinstr (set rs p v) q ∨
      nextinstr_nf (set (undef_regs [.IR .IR14] rs) p v) q = .Vundef := by
  simp only [nextinstr_nf, nextinstr, undef_regs, set_other _ _ _ _ hq]
  by_cases hc : ∃ c, q = .CR c
  · obtain ⟨c, rfl⟩ := hc
    exact .inr rfl
  · have e : ∀ x : Regset, undef_flags x q = x q := fun x => by
      cases q <;> first | rfl | exact absurd ⟨_, rfl⟩ hc
    rw [e]
    by_cases e₁ : q = p
    · subst e₁; rw [set_same, set_same]; exact .inl rfl
    · rw [set_other _ _ _ _ e₁, set_other _ _ _ _ e₁]
      by_cases e₂ : q = .IR .IR14
      · subst e₂; rw [set_same]; exact .inr rfl
      · rw [set_other _ _ _ _ e₂]; exact .inl rfl

/-- After a builtin without a result, against an instruction that sets nothing. -/
theorem keep_le (rs : Regset) (q : Preg) (hq : q ≠ .PC) :
    nextinstr_nf (undef_regs [.IR .IR14] rs) q = nextinstr rs q ∨ nextinstr_nf (undef_regs [.IR .IR14] rs) q = .Vundef := by
  simp only [nextinstr_nf, nextinstr, undef_regs, set_other _ _ _ _ hq]
  by_cases hc : ∃ c, q = .CR c
  · obtain ⟨c, rfl⟩ := hc
    exact .inr rfl
  · have e : ∀ x : Regset, undef_flags x q = x q := fun x => by
      cases q <;> first | rfl | exact absurd ⟨_, rfl⟩ hc
    rw [e]
    by_cases e₂ : q = .IR .IR14
    · subst e₂; rw [set_same]; exact .inr rfl
    · rw [set_other _ _ _ _ e₂]; exact .inl rfl

/-! ## The address -/

theorem mapM_one {α β : Type} {g : α → Option β} {a : α} {l : List β} (h : [a].mapM g = some l) : ∃ b, g a = some b ∧ l = [b] := by
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def] at h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨b, hb, rfl⟩

theorem mapM_two {α β : Type} {g : α → Option β} {a a' : α} {l : List β} (h : [a, a'].mapM g = some l) :
    ∃ b b', g a = some b ∧ g a' = some b' ∧ l = [b, b'] := by
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def] at h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b', hb', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u, hu, hb'⟩ := Option.bind_eq_some_iff.mp hb'
  cases hb'
  cases h
  exact ⟨b, u, hb, hu, rfl⟩

theorem access_address {g : Symbols} {sp : Val} {a : BuiltinArg Preg} {b : Ireg} {o : Int32} {bb : Block} {ofs : Ptrofs}
    (h : accessOf a = some (b, o)) (ev : eval_builtin_arg cfg g rs sp m a = some (.Vptr bb ofs)) :
    Val.add (rs (.IR b)) (.Vint o) = .Vptr bb ofs := by
  unfold accessOf at h
  split at h <;> cases h
  · have e : rs (.IR b) = .Vptr bb ofs := Option.some.inj ev
    rw [e]
    simp [Val.add, I32.add]
  · exact Option.some.inj ev

/-! ## Integers of 64 bits

    Two words, the low one at the lower address. -/

section long
variable {mem : Memory} {wa : BitVec 32} {addr : Val} {b d₁ d₂ hi lo : Ireg} {k₁ k₂ o : Int32} {l₁ l₂ : List Item} {v₁ v₂ : Val}
  {bb : Block} {ofs : Ptrofs}

theorem decode_long (little : cfg.big_endian = false) {l : List Memval} {a : Address} (h : Bytes A l mem a) (hl : l.length = 8) :
    RepD A (Val.fromTarget cfg (cfg.target.decode_val .Mint64 l)) (BitVec.ofNat 64 (readBytes mem a 8)) := by
  have big : cfg.target.big_endian = false := little
  unfold Target.decode_val
  cases hp : proj_bytes l with
  | some bl =>
    have e : cfg.target.decode_int bl = readBytes mem a 8 := by
      rw [← hl, Target.decode_int, Target.rev_if_be, big]
      exact h.integer hp
    dsimp only
    rw [e]
    simp only [Val.fromTarget, RepD, I64.repr, BitVec.ofInt_natCast]
  | none => trivial

/-- The halves of a 64-bit integer in memory. -/
theorem MemRel.loadL (rel : MemRel A m mem) (little : cfg.big_endian = false) (h : Memory.loadv cfg .Mint64 m addr = some v)
    (ha : Rep A addr wa) :
    Rep A (Val.loword v) (BitVec.ofNat 32 (readBytes mem wa 4)) ∧ Rep A (Val.hiword v) (BitVec.ofNat 32 (readBytes mem (wa + 4) 4)) := by
  obtain ⟨l, hl, len, rfl⟩ := loadv_bytes rel h ha
  have d := decode_long (cfg := cfg) little hl len
  rw [read_halves] at d
  generalize Val.fromTarget cfg (cfg.target.decode_val .Mint64 l) = v at d
  cases v <;> first | exact ⟨trivial, trivial⟩ | skip
  rename_i n
  have d : join _ _ = n := d
  subst d
  exact ⟨(low_join _ _).symm, (high_join _ _).symm⟩

theorem add_four {x : Val} (h : Val.add x (.Vint o) = .Vptr bb ofs) : Val.add x (.Vint (o + 4)) = .Vptr bb (ofs + 4) := by
  cases x <;> simp only [Val.add] at h <;> try contradiction
  cases h
  simp only [Val.add, I32.add, BitVec.add_assoc]

/-- What a load of a word needs to know about its address. -/
def WordAt (A : Place) (Z : Zones) (mem : Memory) (addr v : Val) : Prop :=
  ∀ w, Rep A addr w → aligned w 4 = true ∧ Rep A v (BitVec.ofNat 32 (readBytes mem w 4)) ∧ ∀ k < 4, Z.readable (w + BitVec.ofNat 32 k)

/-- Two loads from the same base register, of which the first keeps it. -/
theorem two_loads (st : Start A Z r m s) (hw : words i = 2)
    (h₁ : access true false .off d₁ b (.SOimm k₁) = some l₁) (h₂ : access true false .off d₂ b (.SOimm k₂) = some l₂) (ne : b ≠ d₁)
    (a₁ : WordAt A Z s.mem (Val.add (r.rs (.IR b)) (.Vint k₁)) v₁) (a₂ : WordAt A Z s.mem (Val.add (r.rs (.IR b)) (.Vint k₂)) v₂) :
    Fits A Z cfg.target i (l₁ ++ l₂) s ⟨.of (nextinstr (set (nextinstr (set r.rs (.IR d₁) v₁)) (.IR d₂) v₂)), m⟩ := by
  obtain ⟨⟨up₁, o₁⟩, ho₁, hl₁⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨⟨up₂, o₂⟩, ho₂, hl₂⟩ := Option.bind_eq_some_iff.mp h₂
  cases Option.some.inj hl₁
  cases Option.some.inj hl₂
  obtain ⟨x₁, hx₁, addr₁⟩ := offset_rep st.regs.core ho₁
  obtain ⟨al₁, hv₁, rd₁⟩ := a₁ _ (addr₁ _ _ (st.regs.core.x b))
  have he₁ : exec cfg.target (.mem true false up₁ .off (num b) (num d₁) o₁) s =
      some (s.setR (num d₁) (BitVec.ofNat 32 (readBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4))).next := by
    rw [exec_mem hx₁]
    exact congrArg (fun y => y.bind fun s' => some s'.next) (transfer_off (ext := BitVec.ofNat 32) (load := true) (d := d₁) al₁)
  have c₁ := (st.regs.core.setR d₁ hv₁).next
  obtain ⟨x₂, hx₂, addr₂⟩ := offset_rep c₁ ho₂
  have rb : Rep A (r.rs (.IR b)) ((s.setR (num d₁) (BitVec.ofNat 32 (readBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4))).next.x (num b)) := by
    have := c₁.x b
    rwa [show nextinstr (set r.rs (.IR d₁) v₁) (.IR b) = r.rs (.IR b) from by
      simp [nextinstr, Asm.set, show (Preg.IR b) ≠ .IR d₁ from fun e => ne (by cases e; rfl)]] at this
  obtain ⟨al₂, hv₂, rd₂⟩ := a₂ _ (addr₂ _ _ rb)
  have he₂ := (exec_mem (t := cfg.target) (load := true) (byte := false) (idx := .off) (up := up₂) (b := b) (d := d₂) hx₂).trans
    (congrArg (fun y => y.bind fun s' => some s'.next) (transfer_off (ext := BitVec.ofNat 32) (load := true) (d := d₂) al₂))
  refine ⟨_, .two (perform_always he₁) (perform_always he₂) rfl rfl (by decide) (by decide) rfl
    ⟨fun _ _ => rfl, .of (loads_mem hx₁) rd₁⟩ ⟨fun _ _ => rfl, .of (loads_mem hx₂) rd₂⟩, ⟨((c₁.setR d₂ hv₂).next).of, st.mem, st.layout⟩, ?_⟩
  rw [hw]
  show s.pc + 4 + 4 = s.pc + 8
  rw [BitVec.add_assoc]
  rfl

/-- After a builtin that sets two registers, against two instructions. -/
theorem split_le (ne : lo ≠ hi) (rs S : Regset) (vl vh : Val) (hlo : S (.IR lo) = vl) (hhi : S (.IR hi) = vh)
    (rest : ∀ q, q ≠ .PC → q ≠ .IR lo → q ≠ .IR hi → S q = rs q) (q : Preg) (hq : q ≠ .PC) :
    nextinstr_nf (set (set (undef_regs [.IR .IR14] rs) (.IR hi) vh) (.IR lo) vl) q = S q ∨
      nextinstr_nf (set (set (undef_regs [.IR .IR14] rs) (.IR hi) vh) (.IR lo) vl) q = .Vundef := by
  simp only [nextinstr_nf, nextinstr, undef_regs, set_other _ _ _ _ hq]
  by_cases hc : ∃ c, q = .CR c
  · obtain ⟨c, rfl⟩ := hc
    exact .inr rfl
  · have e : ∀ x : Regset, undef_flags x q = x q := fun x => by
      cases q <;> first | rfl | exact absurd ⟨_, rfl⟩ hc
    rw [e]
    by_cases e₁ : q = .IR lo
    · subst e₁; rw [set_same, hlo]; exact .inl rfl
    · rw [set_other _ _ _ _ e₁]
      by_cases e₂ : q = .IR hi
      · subst e₂; rw [set_same, hhi]; exact .inl rfl
      · rw [set_other _ _ _ _ e₂, rest q hq e₁ e₂]
        by_cases e₃ : q = .IR .IR14
        · subst e₃; rw [set_same]; exact .inr rfl
        · rw [set_other _ _ _ _ e₃]; exact .inl rfl

/-- A 64-bit integer is loaded by two instructions. -/
theorem long_load (st : Start A Z r m s) (little : cfg.big_endian = false) (hw : words i = 2) (hl : longLoad b o hi lo = some l)
    (ha : Val.add (r.rs (.IR b)) (.Vint o) = .Vptr bb ofs) (load : Memory.loadv cfg .Mint64 m (.Vptr bb ofs) = some v) :
    Fits A Z cfg.target i l s
      ⟨.of (nextinstr_nf (set (set (undef_regs [.IR .IR14] r.rs) (.IR hi) (Val.hiword v)) (.IR lo) (Val.loword v))), m⟩ := by
  have low : WordAt A Z s.mem (Val.add (r.rs (.IR b)) (.Vint o)) (Val.loword v) := by
    intro w rep
    rw [ha] at rep
    exact ⟨st.layout.load_aligned load rep, (st.mem.loadL little load rep).1, fun k hk => st.layout.load load rep k (Nat.lt_trans hk (by decide))⟩
  have high : WordAt A Z s.mem (Val.add (r.rs (.IR b)) (.Vint (o + 4))) (Val.hiword v) := by
    intro w rep
    rw [add_four ha] at rep
    obtain ⟨a, ha', rfl⟩ := rep
    have rep : Rep A (.Vptr bb ofs) (a + ofs) := ⟨a, ha', rfl⟩
    rw [show a + (ofs + 4) = a + ofs + 4 from (BitVec.add_assoc _ _ _).symm]
    have al : (a + ofs).toNat % 4 = 0 := by
      simpa [aligned] using (show aligned (a + ofs) 4 = true from st.layout.load_aligned load rep)
    refine ⟨aligned_add al 1, (st.mem.loadL little load rep).2, fun k hk => ?_⟩
    have := st.layout.load load rep (4 + k) (show 4 + k < 8 by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  unfold longLoad at hl
  split at hl
  · cases hl
  next ne =>
    split at hl
    next same =>
      subst same
      obtain ⟨l₁, h₁, hl⟩ := Option.bind_eq_some_iff.mp hl
      obtain ⟨l₂, h₂, hl⟩ := Option.bind_eq_some_iff.mp hl
      cases hl
      exact (two_loads st hw h₁ h₂ ne high low).weaken
        (split_le ne _ _ _ _ (by simp [nextinstr, Asm.set]) (by simp [nextinstr, Asm.set, show ¬hi = b from fun e => ne e.symm])
          fun q hq n₁ n₂ => by simp [nextinstr, Asm.set, hq, n₁, n₂])
    next other =>
      obtain ⟨l₁, h₁, hl⟩ := Option.bind_eq_some_iff.mp hl
      obtain ⟨l₂, h₂, hl⟩ := Option.bind_eq_some_iff.mp hl
      cases hl
      exact (two_loads st hw h₁ h₂ other low high).weaken
        (split_le ne _ _ _ _ (by simp [nextinstr, Asm.set, ne]) (by simp [nextinstr, Asm.set]) fun q hq n₁ n₂ => by simp [nextinstr, Asm.set, hq, n₁, n₂])

/-! ### Stores -/

theorem RepD.long {w₁ w₂ : BitVec 32} (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : RepD A (Val.longofwords v₁ v₂) (join w₁ w₂) := by
  unfold Val.longofwords
  split
  · rw [show w₁ = _ from h₁, show w₂ = _ from h₂]
    exact (ofwords_join _ _).symm
  · exact True.intro

theorem RepD.encode_long (little : cfg.big_endian = false) {d : BitVec 64} (h : RepD A v d) (k : Nat)
    (hk : k < (cfg.target.encode_val .Mint64 (v.toTarget cfg)).length) :
    RepByte A (cfg.target.encode_val .Mint64 (v.toTarget cfg))[k] (byte k d) := by
  cases v
  case Vlong n =>
    have := hk
    rw [Target.encode_val_length] at this
    change RepByte A (inj_bytes (cfg.target.encode_int 8 (I64.unsigned n)))[k] _
    rw [encode_int_get little, show d = _ from h]
    exact encoded_byte _ _ this
  all_goals
    change RepByte A (List.replicate 8 Memval.Undef)[k] _
    rw [List.getElem_replicate]
    trivial

/-- A store of a 64-bit integer, and the addresses that it writes. -/
theorem MemRel.storeL (rel : MemRel A m mem) (little : cfg.big_endian = false) (lay : Layout A Z m) {d : BitVec 64}
    (h : Memory.storev cfg .Mint64 m addr v = some m') (ha : Rep A addr wa) (hv : RepD A v d) :
    MemRel A m' (writeBytes mem wa 8 d) ∧ Layout A Z m' ∧ ∀ k < 8, ¬ Z.fixed (wa + BitVec.ofNat 32 k) := by
  obtain ⟨b, o, a, ha', rfl, h⟩ := storev_bytes h ha
  have len : (cfg.target.encode_val .Mint64 (v.toTarget cfg)).length = 8 := by rw [Target.encode_val_length]; rfl
  have := rel.storebytes lay h ha' (Nat.le_of_eq len) fun k hk => hv.encode_long little k hk
  rw [len] at this
  refine ⟨this.1, this.2.1, fun k hk fixed => ?_⟩
  have valid := Mem.storebytes_range_perm _ _ _ _ _ h
  rw [BitVec.add_assoc, ← ofInt_add_ofNat] at fixed
  exact lay.free _ _ _ (valid (o + k) (by rw [len]; omega)) ha' fixed

theorem writeBytes_add (mem : Memory) (a : Address) (k n : Nat) (w : BitVec 64) :
    writeBytes mem a (k + n) w = writeBytes (writeBytes mem a k w) (a + BitVec.ofNat 32 k) n (w >>> (8 * k)) := by
  induction k generalizing mem a w with
  | zero => simp [writeBytes]
  | succ k ih =>
    have e : 8 * (k + 1) = 8 + 8 * k := by omega
    rw [show k + 1 + n = (k + n) + 1 by omega, e, BitVec.shiftRight_add, add_succ]
    exact ih _ _ _

theorem writeBytes_congr (mem : Memory) (a : Address) (n : Nat) {w w' : BitVec 64} (h : ∀ k < n, byte k w = byte k w') :
    writeBytes mem a n w = writeBytes mem a n w' := by
  induction n generalizing mem a w w' with
  | zero => rfl
  | succ n ih =>
    rw [writeBytes, writeBytes]
    have h0 := h 0 (by omega)
    rw [byte_zero, byte_zero] at h0
    rw [h0]
    exact ih _ _ fun k hk => by
      have := h (k + 1) (by omega)
      rwa [byte_succ, byte_succ] at this

theorem byte_join_low (h l : BitVec 32) {k : Nat} (hk : k < 4) : byte k (join h l) = byte k (l.setWidth 64) := by
  have := byte_low hk (join h l)
  rw [low_join] at this
  exact this.symm

theorem byte_join_high (h l : BitVec 32) {k : Nat} (hk : k < 4) : byte k (join h l >>> (8 * 4)) = byte k (h.setWidth 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : ¬ (8 * 4 + (8 * k + i) < 32) := by omega
  simp [byte_getLsbD, BitVec.getLsbD_ushiftRight, join, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, this,
    show 8 * 4 + (8 * k + i) - 32 = 8 * k + i by omega, show 8 * k + i < 64 by omega]
  have bit : (h ++ l).getLsbD (32 + (8 * k + i)) = h.getLsbD (8 * k + i) := by
    rw [BitVec.getLsbD_append]
    simp
  rw [bit]

/-- Two words are written as one integer. -/
theorem write_halves (mem : Memory) (a : Address) (h l : BitVec 32) :
    writeBytes (writeBytes mem a 4 (l.setWidth 64)) (a + 4) 4 (h.setWidth 64) = writeBytes mem a 8 (join h l) := by
  show _ = writeBytes mem a (4 + 4) (join h l)
  rw [writeBytes_add, writeBytes_congr mem a 4 fun k hk => byte_join_low h l hk]
  exact (writeBytes_congr _ _ 4 fun k hk => byte_join_high h l hk).symm

/-- A 64-bit integer is stored by two instructions. -/
theorem long_store (st : Start A Z r m s) (little : cfg.big_endian = false) (hw : words i = 2)
    (h₁ : access false false .off lo b (.SOimm o) = some l₁) (h₂ : access false false .off hi b (.SOimm (o + 4)) = some l₂)
    (ha : Val.add (r.rs (.IR b)) (.Vint o) = .Vptr bb ofs)
    (store : Memory.storev cfg .Mint64 m (.Vptr bb ofs) (Val.longofwords (r.rs (.IR hi)) (r.rs (.IR lo))) = some m') :
    Fits A Z cfg.target i (l₁ ++ l₂) s ⟨.of (nextinstr r.rs), m'⟩ := by
  obtain ⟨⟨up₁, o₁⟩, ho₁, hl₁⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨⟨up₂, o₂⟩, ho₂, hl₂⟩ := Option.bind_eq_some_iff.mp h₂
  cases Option.some.inj hl₁
  cases Option.some.inj hl₂
  obtain ⟨x₁, hx₁, addr₁⟩ := offset_rep st.regs.core ho₁
  obtain ⟨x₂, hx₂, addr₂⟩ := offset_rep st.regs.core ho₂
  have rep₁ : Rep A (.Vptr bb ofs) (shifted up₁ (s.x (num b)) x₁) := ha ▸ addr₁ _ _ (st.regs.core.x b)
  have rep₂ : Rep A (.Vptr bb (ofs + 4)) (shifted up₂ (s.x (num b)) x₂) := add_four ha ▸ addr₂ _ _ (st.regs.core.x b)
  obtain ⟨a, ha', e₁⟩ := rep₁
  obtain ⟨a', ha'', e₂⟩ := rep₂
  cases ha'.symm.trans ha''
  have e₂ : shifted up₂ (s.x (num b)) x₂ = a + ofs + 4 := e₂.trans (BitVec.add_assoc _ _ _).symm
  have rep : Rep A (.Vptr bb ofs) (a + ofs) := ⟨a, ha', rfl⟩
  obtain ⟨rel, lay, free⟩ := st.mem.storeL little st.layout store rep (RepD.long (st.regs.core.x hi) (st.regs.core.x lo))
  have al : (a + ofs).toNat % 4 = 0 := by
    simpa [aligned] using (show aligned (a + ofs) 4 = true from st.layout.store_aligned store rep)
  have al₁ : aligned (shifted up₁ (s.x (num b)) x₁) 4 = true := by rw [e₁]; simpa [aligned] using al
  have al₂ : aligned (shifted up₂ (s.x (num b)) x₂) 4 = true := by rw [e₂]; exact aligned_add al 1
  have he₁ : exec cfg.target (.mem false false up₁ .off (num b) (num lo) o₁) s = some (({ s with mem := (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) } : MState).next) :=
    (exec_mem (t := cfg.target) (load := false) (byte := false) (idx := .off) (up := up₁) (b := b) (d := lo) hx₁).trans
      (congrArg (fun y => y.bind fun s' => some s'.next) (transfer_off (ext := BitVec.ofNat 32) (load := false) (d := lo) al₁))
  have he₂ : exec cfg.target (.mem false false up₂ .off (num b) (num hi) o₂) (({ s with mem := (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) } : MState).next) = some (({ (({ s with mem := (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) } : MState).next) with mem := (writeBytes (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) (shifted up₂ (s.x (num b)) x₂) 4 ((s.x (num hi)).setWidth 64)) } : MState).next) :=
    (exec_mem (s := ({ s with mem := (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) } : MState).next) (t := cfg.target) (load := false) (byte := false) (idx := .off) (up := up₂) (b := b) (d := hi) hx₂).trans
      (congrArg (fun y => y.bind fun s' => some s'.next) (transfer_off (s := ({ s with mem := (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) } : MState).next) (ext := BitVec.ofNat 32) (load := false) (d := hi) al₂))
  have k₁ : ∀ x, Z.fixed x → (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) x = s.mem x := by
    intro x hx
    apply writeBytes_other
    rintro k hk rfl
    rw [e₁] at hx
    exact free k (by omega) hx
  have k₂ : ∀ x, Z.fixed x → (writeBytes (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) (shifted up₂ (s.x (num b)) x₂) 4 ((s.x (num hi)).setWidth 64)) x = (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) x := by
    intro x hx
    apply writeBytes_other
    rintro k hk rfl
    have e : (4 : BitVec 32) + BitVec.ofNat 32 k = BitVec.ofNat 32 (4 + k) := by rw [BitVec.ofNat_add]; rfl
    rw [e₂, BitVec.add_assoc, e] at hx
    exact free (4 + k) (by omega) hx
  have rel' : MemRel A m' (writeBytes (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) (shifted up₂ (s.x (num b)) x₂) 4 ((s.x (num hi)).setWidth 64)) := by
    rw [e₁, e₂, write_halves]
    exact rel
  have core : Core A (nextinstr r.rs) (({ (({ s with mem := (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) } : MState).next) with mem := (writeBytes (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) (shifted up₂ (s.x (num b)) x₂) 4 ((s.x (num hi)).setWidth 64)) } : MState).next) :=
    st.regs.core.congr (fun q hq => by simp [nextinstr, Asm.set, hq]) rfl rfl rfl
  have q₁ : Quiet Z (.mem false false up₁ .off (num b) (num lo) o₁) s (({ s with mem := (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) } : MState).next) := { keep := k₁ }
  have q₂ : Quiet Z (.mem false false up₂ .off (num b) (num hi) o₂) (({ s with mem := (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) } : MState).next) (({ (({ s with mem := (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) } : MState).next) with mem := (writeBytes (writeBytes s.mem (shifted up₁ (s.x (num b)) x₁) 4 ((s.x (num lo)).setWidth 64)) (shifted up₂ (s.x (num b)) x₂) 4 ((s.x (num hi)).setWidth 64)) } : MState).next) := { keep := k₂ }
  refine ⟨_, .two (perform_always he₁) (perform_always he₂) rfl rfl (by decide) (by decide) rfl q₁ q₂, ⟨core.of, rel', lay⟩, ?_⟩
  rw [hw]
  show s.pc + 4 + 4 = s.pc + 8
  rw [BitVec.add_assoc]
  rfl

end long

/-- A builtin has one word or two. -/
theorem builtin_words (ef : ExternalFunction) (args : List (BuiltinArg Preg)) (res : BuiltinRes Preg) :
    words (.Pbuiltin ef args res) ≠ 0 := by
  cases ef <;> first
    | (intro h; cases h; done)
    | (rename_i c; cases c <;> intro h <;> cases h)

/-! ## The step -/

/-- The words of a volatile access do what the builtin does, when no variable
    is volatile. -/
theorem volatile_step (st : Start A Z r m s) (little : cfg.big_endian = false) (ord : Ordinary cfg ext) (calm : Calm ge)
    {ef : ExternalFunction} {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg} {vs : List Val} {tr : ARM.Trace}
    (hl : builtinWords ef args res = some l)
    (ha : args.mapM (eval_builtin_arg cfg ge.symbols r.rs (r.rs (.IR .IR13)) m) = some vs)
    (he : ext ef ge.toSenv vs m tr v m') :
    tr = [] ∧ Fits A Z cfg.target (.Pbuiltin ef args res) l s
      ⟨.of (nextinstr_nf (set_res res v (undef_regs (.IR .IR14 :: (destroyed_by_builtin ef).map preg_of) r.rs))), m'⟩ := by
  unfold builtinWords at hl
  split at hl
  · next c a res =>
    obtain ⟨⟨b, o⟩, hacc, hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨va, ev, rfl⟩ := mapM_one ha
    rw [ord.load] at he
    cases he with
    | intro h =>
    cases h with
    | vol hv => rw [calm] at hv; cases hv
    | nonvol _ load =>
      refine ⟨rfl, ?_⟩
      have whole := load
      rw [← access_address hacc ev] at load
      dsimp only at hl
      unfold volatileLoad at hl
      split at hl
      · exact long_load st little rfl hl (access_address hacc ev) whole
      · exact (ldr_fits st little rfl hl rfl (fun _ => rfl) (by decide) load).weaken (set_le _ _ _)
      · exact (ldrh_fits st little rfl hl rfl rfl (fun _ => rfl) (by decide) load).weaken (set_le _ _ _)
      · exact (ldrh_fits st little rfl hl rfl rfl (fun _ => rfl) (by decide) load).weaken (set_le _ _ _)
      · exact (ldrh_fits st little rfl hl rfl rfl (fun _ => rfl) (by decide) load).weaken (set_le _ _ _)
      · exact (ldr_fits st little rfl hl rfl (fun _ => rfl) (by decide) load).weaken (set_le _ _ _)
      · exact (flds_fits st little rfl hl load).weaken (set_le _ _ _)
      · exact (fldd_fits st little rfl hl (.inl rfl) load).weaken (set_le _ _ _)
      · cases hl
  · next c a src =>
    obtain ⟨⟨b, o⟩, hacc, hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨va, vsrc, ev, evs, rfl⟩ := mapM_two ha
    rw [ord.store] at he
    cases he with
    | intro h =>
    cases h with
    | vol hv => rw [calm] at hv; cases hv
    | nonvol _ store =>
      refine ⟨rfl, ?_⟩
      have whole := store
      rw [← access_address hacc ev] at store
      dsimp only at hl
      unfold volatileStore at hl
      split at hl
      · cases evs
        obtain ⟨l₁, h₁, hl⟩ := Option.bind_eq_some_iff.mp hl
        obtain ⟨l₂, h₂, hl⟩ := Option.bind_eq_some_iff.mp hl
        cases hl
        exact (long_store st little rfl h₁ h₂ (access_address hacc ev) whole).weaken (keep_le _)
      · cases evs; exact (str_fits st little rfl hl rfl store).weaken (keep_le _)
      · cases evs; exact (str_fits st little rfl hl rfl store).weaken (keep_le _)
      · cases evs; exact (strh_fits st little rfl hl rfl store).weaken (keep_le _)
      · cases evs; exact (strh_fits st little rfl hl rfl store).weaken (keep_le _)
      · cases evs; exact (str_fits st little rfl hl rfl store).weaken (keep_le _)
      · cases evs; exact (fst_fits st little rfl hl (.inl rfl) rfl store).weaken (keep_le _)
      · cases evs; exact (fst_fits st little rfl hl (.inr (.inl rfl)) rfl store).weaken (keep_le _)
      · cases hl
  · cases hl

end LCC.ARM.A32
