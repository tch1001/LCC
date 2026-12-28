/- Volatile accesses on the machine.

   In CompCert an access through a volatile lvalue is an event if its block
   is a global variable declared volatile, and an ordinary load or store
   otherwise. The machine has only memory. So the code of a volatile access is
   a load or a store, and it is correct for programs in which no global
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
      rw [← access_address hacc ev] at load
      dsimp only at hl
      unfold volatileLoad at hl
      split at hl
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
      rw [← access_address hacc ev] at store
      dsimp only at hl
      unfold volatileStore at hl
      split at hl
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
