/- The library of the functions in `Stubs.lean`, which run as machine code. It
   does what CompCert's semantics says of its runtime functions. -/
import LCC.ARM.Machine.Program
import LCC.ARM.Machine.Shifts
import LCC.ARM.Machine.LongDivision

namespace LCC.ARM.A32
open Asm Preg LCC.Smallstep
open Expanded (Regs)
open Asmexpand (fixup_result fixup_arguments)

variable {t : Target} {Z : Zones} {cfg : Config} {l : List Item} {base : Address} {s s' s₁ s₂ : MState} {n : Nat} {ef : ExternalFunction} {st : Stub}
  {b : standard_builtin}

/-! ## What the functions compute -/

theorem Does.imp {post post' : MState → MState → Prop} (h : Does t l n post) (sub : ∀ s s', post s s' → post' s s') : Does t l n post' :=
  fun Z s => let ⟨s', w, pc, k, p⟩ := h Z s; ⟨s', w, pc, k, sub _ _ p⟩

/-- The registers hold these arguments, as far as they are integers. -/
def Passed (s : MState) (sg : Signature) (args : List Val) : Prop :=
  ∃ a c, args = [a, c] ∧ (∀ x, a = .Vlong x → join (s.x 1) (s.x 0) = x) ∧
    (sg.sig_args = [.Xlong, .Xlong] ∧ (∀ y, c = .Vlong y → join (s.x 3) (s.x 2) = y) ∨
      sg.sig_args = [.Xlong, .Xint] ∧ ∀ n, c = .Vint n → s.x 2 = n)

theorem total_long [Upper.Conf] {f : Int64 → Int64 → Int64} {a c v : Val} {w : Int64}
    (h : (Upper.mkbuiltin_n2t .Tlong .Tlong .Xlong f).bs_sem [a, c] = some v) (hv : v = .Vlong w) :
    ∃ x y, a = .Vlong x ∧ c = .Vlong y ∧ w = f x y := by
  subst hv
  cases a <;> first | cases h | skip
  cases c <;> cases h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem shift_amount {f : Int64 → Int32 → Int64} {a c v : Val} {w : Int64}
    (h : some (match a, c with | .Vlong x, .Vint n => if I32.ltu n I64.iwordsize' then Val.Vlong (f x n) else .Vundef | _, _ => .Vundef) = some v)
    (hv : v = .Vlong w) : ∃ x n, a = .Vlong x ∧ c = .Vint n ∧ n.toNat < 64 ∧ w = f x n := by
  subst hv
  cases a <;> first | cases h | skip
  cases c <;> first | cases h | skip
  rename_i x n
  simp only [Option.some.injEq] at h
  split at h <;> cases h
  rename_i lt
  refine ⟨x, n, rfl, rfl, ?_, rfl⟩
  simpa [I32.ltu, I64.iwordsize', I32.unsigned, I32.repr, BitVec.ult] using lt

theorem divided {f : Int64 → Int64 → Int64} {a c v : Val} {w : Int64} {p : Int64 → Int64 → Bool}
    (h : (match a, c with | .Vlong x, .Vlong y => if I64.eq y I64.zero || p x y then none else some (Val.Vlong (f x y)) | _, _ => none) = some v)
    (hv : v = .Vlong w) : ∃ x y, a = .Vlong x ∧ c = .Vlong y ∧ y ≠ 0 ∧ w = f x y := by
  subst hv
  cases a <;> first | cases h | skip
  cases c <;> first | cases h | skip
  rename_i x y
  dsimp only at h
  split at h <;> cases h
  rename_i ne
  refine ⟨x, y, rfl, rfl, ?_, rfl⟩
  rintro rfl
  exact ne rfl

private theorem unsigned {f : Int64 → Int64 → Int64} {a c : Val} :
    (match a, c with | .Vlong x, .Vlong y => if I64.eq y I64.zero || false then none else some (Val.Vlong (f x y)) | _, _ => none) =
      match a, c with | .Vlong x, .Vlong y => if I64.eq y I64.zero then none else some (Val.Vlong (f x y)) | _, _ => none := by
  simp only [Bool.or_false]

/-- A function of the library computes what its CompCert name means. -/
theorem stub_does (h : stubOf b = some st) : Does t st.code st.steps fun s s' =>
    ∀ args v w, Passed s (standard_builtin_sig b) args → Builtins.function cfg b args = some v → v = .Vlong w → join (s'.x 1) (s'.x 0) = w := by
  letI : Upper.Conf := ⟨cfg⟩
  have longs : ∀ {f : Int64 → Int64 → Int64} {s s' : MState}, join (s'.x 1) (s'.x 0) = f (join (s.x 1) (s.x 0)) (join (s.x 3) (s.x 2)) →
      ∀ args v w, (∃ a c, args = [a, c] ∧ (∀ x, a = .Vlong x → join (s.x 1) (s.x 0) = x) ∧ (∀ y, c = .Vlong y → join (s.x 3) (s.x 2) = y)) →
        (Upper.mkbuiltin_n2t .Tlong .Tlong .Xlong f).bs_sem args = some v → v = .Vlong w → join (s'.x 1) (s'.x 0) = w := by
    rintro f s s' p args v w ⟨a, c, rfl, ha, hc⟩ h hv
    obtain ⟨x, y, rfl, rfl, rfl⟩ := total_long h hv
    rw [p, ha _ rfl, hc _ rfl]
  have both : ∀ {s : MState} {sg : Signature} {args}, sg.sig_args = [.Xlong, .Xlong] → Passed s sg args →
      ∃ a c, args = [a, c] ∧ (∀ x, a = .Vlong x → join (s.x 1) (s.x 0) = x) ∧ (∀ y, c = .Vlong y → join (s.x 3) (s.x 2) = y) := by
    rintro s sg args e ⟨a, c, h, ha, ⟨-, hc⟩ | ⟨h', -⟩⟩
    · exact ⟨a, c, h, ha, hc⟩
    · cases e.symm.trans h'
  have amount : ∀ {s : MState} {sg : Signature} {args}, sg.sig_args = [.Xlong, .Xint] → Passed s sg args →
      ∃ a c, args = [a, c] ∧ (∀ x, a = .Vlong x → join (s.x 1) (s.x 0) = x) ∧ (∀ n, c = .Vint n → s.x 2 = n) := by
    rintro s sg args e ⟨a, c, h, ha, ⟨h', -⟩ | ⟨-, hc⟩⟩
    · cases e.symm.trans h'
    · exact ⟨a, c, h, ha, hc⟩
  have small : ∀ {n : Int32}, n.toNat < 64 → (I64.repr (I32.unsigned n)).toNat = n.toNat := fun {n} h => by
    rw [I64.repr, I32.unsigned, BitVec.toNat_ofInt]; omega
  cases b <;> cases h
  case BI_i64_umulh => exact highUnsigned_does.imp fun s s' p args v w h => longs p args v w (both rfl h)
  case BI_i64_smulh => exact highSigned_does.imp fun s s' p args v w h => longs p args v w (both rfl h)
  case BI_i64_shl =>
    refine shiftLeft_does.imp fun s s' p args v w h f hv => ?_
    obtain ⟨a, c, rfl, ha, hc⟩ := amount rfl h
    obtain ⟨x, n, rfl, rfl, lt, rfl⟩ := shift_amount f hv
    rw [p (by rw [hc _ rfl]; exact lt), ha _ rfl, hc _ rfl]
    exact (congrArg (fun k => x <<< k) (small lt)).symm
  case BI_i64_shr =>
    refine shiftRight_does.imp fun s s' p args v w h f hv => ?_
    obtain ⟨a, c, rfl, ha, hc⟩ := amount rfl h
    obtain ⟨x, n, rfl, rfl, lt, rfl⟩ := shift_amount f hv
    rw [p (by rw [hc _ rfl]; exact lt), ha _ rfl, hc _ rfl]
    exact (congrArg (fun k => x >>> k) (small lt)).symm
  case BI_i64_sar =>
    refine shiftSigned_does.imp fun s s' p args v w h f hv => ?_
    obtain ⟨a, c, rfl, ha, hc⟩ := amount rfl h
    obtain ⟨x, n, rfl, rfl, lt, rfl⟩ := shift_amount f hv
    rw [p (by rw [hc _ rfl]; exact lt), ha _ rfl, hc _ rfl]
    exact (congrArg (fun k => x.sshiftRight k) (small lt)).symm
  case BI_i64_udiv =>
    refine quotientUnsigned_does.imp fun s s' p args v w h f hv => ?_
    obtain ⟨a, c, rfl, ha, hc⟩ := both rfl h
    obtain ⟨x, y, rfl, rfl, ne, rfl⟩ := divided (f := I64.divu) (p := fun _ _ => false) (by rw [← f]; exact unsigned) hv
    rw [p (by rw [hc _ rfl]; exact ne), ha _ rfl, hc _ rfl]
  case BI_i64_umod =>
    refine remainderUnsigned_does.imp fun s s' p args v w h f hv => ?_
    obtain ⟨a, c, rfl, ha, hc⟩ := both rfl h
    obtain ⟨x, y, rfl, rfl, ne, rfl⟩ := divided (f := I64.modu) (p := fun _ _ => false) (by rw [← f]; exact unsigned) hv
    rw [p (by rw [hc _ rfl]; exact ne), ha _ rfl, hc _ rfl]
  case BI_i64_sdiv =>
    refine quotientSigned_does.imp fun s s' p args v w h f hv => ?_
    obtain ⟨a, c, rfl, ha, hc⟩ := both rfl h
    obtain ⟨x, y, rfl, rfl, ne, rfl⟩ := divided (f := I64.divs) (p := fun x y => I64.eq x (I64.repr I64.min_signed) && I64.eq y I64.mone) f hv
    rw [p (by rw [hc _ rfl]; exact ne), ha _ rfl, hc _ rfl]
  case BI_i64_smod =>
    refine remainderSigned_does.imp fun s s' p args v w h f hv => ?_
    obtain ⟨a, c, rfl, ha, hc⟩ := both rfl h
    obtain ⟨x, y, rfl, rfl, ne, rfl⟩ := divided (f := I64.mods) (p := fun x y => I64.eq x (I64.repr I64.min_signed) && I64.eq y I64.mone) f hv
    rw [p (by rw [hc _ rfl]; exact ne), ha _ rfl, hc _ rfl]

/-! ## The library -/

theorem Walk.determ (h₁ : Walk t Z l base n s s₁) (h₂ : Walk t Z l base n s s₂) (small : l.length ≤ 1073741824) : s₁ = s₂ := by
  induction h₁ with
  | done => cases h₂; rfl
  | step k hpc hi _ he _ _ ih =>
    cases h₂ with
    | step k' hpc' hi' _ he' _ tail =>
      have lt := (List.getElem?_eq_some_iff.mp hi).1
      have lt' := (List.getElem?_eq_some_iff.mp hi').1
      have e : k = k' := by
        have := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp (hpc.symm.trans hpc'))
        simp only [BitVec.toNat_ofNat] at this
        omega
      subst e
      cases hi.symm.trans hi'
      cases he.symm.trans he'
      exact ih tail

theorem stub_small (h : stub ef = some st) : st.code.length ≤ 1073741824 ∧ 0 < st.steps := by
  unfold stub at h
  split at h <;> try contradiction
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
  cases b <;> cases h <;> decide

/-- Library functions run as machine code, at the addresses `entry`. -/
def runtime (t : Target) (Z : Zones) (entry : Address → Option ExternalFunction) : Library where
  entry := entry
  run ef s tr s' := tr = [] ∧ ∃ st, stub ef = some st ∧ Walk t Z st.code s.pc st.steps s s'

variable [Caller] {size : Int} {p : Asm.Program} {address : Ident → Option Address} {entry : Address → Option ExternalFunction} {calls : Calls}

attribute [local instance] byteOffsets

theorem runtime_faithful (little : cfg.big_endian = false)
    (known : ∀ b ef, (Genv.globalenv p).find_funct_ptr b = some (.External ef) → stub ef ≠ none) :
    Faithful cfg (Events.external_call cfg calls) size p Z address (runtime cfg.target Z entry) where
  determ := by
    rintro ef s s₁ s₂ t₁ t₂ ⟨rfl, st, h₁, w₁⟩ ⟨rfl, st', h₂, w₂⟩
    cases h₁.symm.trans h₂
    exact ⟨.silent, fun _ => w₁.determ w₂ (stub_small h₁).1⟩
  events := by
    rintro ef s s' tr ⟨rfl, -⟩
    exact Nat.zero_le _
  simulates := by
    intro A r r' m m' s b ef args v tr _ start world hpc func ha hr hargs he
    obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.mp (known b ef func)
    have hst' := hst
    unfold stub at hst
    split at hst <;> try contradiction
    rename_i name sg
    obtain ⟨bi, kn, code⟩ := Option.bind_eq_some_iff.mp hst
    cases Builtins.known_sig kn
    have he : Events.builtin cfg bi (Genv.globalenv p).toSenv args m tr v m' := by
      have : Events.named cfg calls name (standard_builtin_sig bi) = Events.builtin cfg bi := by rw [Events.named, kn]
      rw [← this]; exact he
    cases he with
    | intro value =>
      obtain ⟨s', walk, pc, keeps, post⟩ := stub_does (t := cfg.target) (cfg := cfg) code Z s
      refine ⟨A, s', fun _ _ h => h, ⟨rfl, st, hst', walk⟩, pc, fun x _ => by rw [keeps.mem], ?_⟩
      have copies : fixup_arguments cfg .incoming (standard_builtin_sig bi) = [] ∧ fixup_result cfg .outgoing (standard_builtin_sig bi) = [] := by
        unfold fixup_arguments fixup_result Asmexpand.argumentCopies Asmexpand.resultCopies useHF
        rw [little]
        cases bi <;> cases code <;> cases cfg.abi <;> exact ⟨rfl, rfl⟩
      have same : r' = r := by
        rw [hr]
        change Expanded.moves (fixup_arguments cfg .incoming (standard_builtin_sig bi)) r = r
        rw [copies.1]; rfl
      subst same
      clear hr
      have passed : Passed s (standard_builtin_sig bi) args := by
        have locs : ∃ q, loc_arguments cfg (standard_builtin_sig bi) = [.Twolong (.R .R1) (.R .R0), q] ∧
            ((standard_builtin_sig bi).sig_args = [.Xlong, .Xlong] ∧ q = .Twolong (.R .R3) (.R .R2) ∨
              (standard_builtin_sig bi).sig_args = [.Xlong, .Xint] ∧ q = .One (.R .R2)) := by
          unfold loc_arguments useHF
          rw [little]
          cases bi <;> cases code <;> cases cfg.abi <;> first | exact ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩ | exact ⟨_, rfl, .inr ⟨rfl, rfl⟩⟩
        obtain ⟨q, locs, second⟩ := locs
        change (loc_arguments cfg (standard_builtin_sig bi)).mapM (extcall_arg_pair cfg r'.rs m) = some args at hargs
        have long : ∀ {h l : Val} {x y : BitVec 32}, Rep A h x → Rep A l y → ∀ w, Val.longofwords h l = .Vlong w → join x y = w := by
          intro h l x y hx hy w e
          cases h <;> first | cases e | skip
          cases l <;> cases e
          rw [show x = _ from hx, show y = _ from hy, ofwords_join]
        rw [locs] at hargs
        rcases second with ⟨two, rfl⟩ | ⟨two, rfl⟩ <;> cases hargs
        · exact ⟨_, _, rfl, long (start.regs.core.x .IR1) (start.regs.core.x .IR0), .inl ⟨two, long (start.regs.core.x .IR3) (start.regs.core.x .IR2)⟩⟩
        · refine ⟨_, _, rfl, long (start.regs.core.x .IR1) (start.regs.core.x .IR0), .inr ⟨two, fun n e => ?_⟩⟩
          have := start.regs.core.x .IR2
          rwa [show r'.rs (.IR .IR2) = .Vint n from e] at this
      have result : loc_external_result cfg (standard_builtin_sig bi) = .Twolong (.IR .IR1) (.IR .IR0) := by
        unfold loc_external_result loc_result
        rw [little]
        cases bi <;> cases code <;> rfl
      have back : returned cfg (standard_builtin_sig bi) v r' =
          .of (set (set (undef_caller_save_regs r'.rs) (.IR .IR1) (Val.hiword v)) (.IR .IR0) (Val.loword v)) := by
        rw [returned, copies.2, result]; rfl
      change Start A Z (returned cfg (standard_builtin_sig bi) v r') m s'
      rw [back]
      have halves : Rep A (Val.hiword v) (s'.x 1) ∧ Rep A (Val.loword v) (s'.x 0) := by
        cases v <;> try exact ⟨trivial, trivial⟩
        rename_i w
        have := post args _ w passed value rfl
        rw [← this]
        exact ⟨(high_join _ _).symm, (low_join _ _).symm⟩
      refine ⟨Core.of ⟨fun i => ?_, fun f => ?_, fun c => ?_⟩, by rw [keeps.mem]; exact start.mem, start.layout⟩
      · cases i <;> first
          | exact halves.2
          | exact halves.1
          | exact (congrArg (Rep A _) (keeps.x _ (by decide))).mpr (start.regs.core.x _)
          | exact trivial
      · cases f <;> first
          | exact (congrArg (RepD A _) (keeps.d _ (by decide))).mpr (start.regs.core.d _)
          | exact trivial
      · cases c <;> exact .undef _

/-! ## The code of the library in memory

The functions become part of the program. Then nothing outside is needed. -/

/-- Nothing outside the program. -/
def alone : Library := ⟨fun _ => none, fun _ _ _ _ => False⟩

/-- The code of every library function is at its address. -/
def Stocked (Z : Zones) (entry : Address → Option ExternalFunction) (mem : Memory) : Prop :=
  ∀ a ef, entry a = some ef → ∃ st, stub ef = some st ∧ a.toNat % 4 = 0 ∧ Holds mem a st.code ∧
    ∀ k < 4 * st.code.length, Z.text (a + BitVec.ofNat 32 k) ∧ a + BitVec.ofNat 32 k ≠ Caller.address

theorem Walk.plus {symbols : Senv.T} {start : MState} (walk : Walk t Z l base n s s') (pos : 0 < n) (aligned : base.toNat % 4 = 0)
    (code : Holds s.mem base l) (text : ∀ k < 4 * l.length, Z.text (base + BitVec.ofNat 32 k) ∧ base + BitVec.ofNat 32 k ≠ Caller.address) :
    (semantics t alone Z symbols start).Plus s E0 s' ∧ ∀ x, Z.fixed x → s'.mem x = s.mem x := by
  suffices h : ∀ {n s₀}, Walk t Z l base n s₀ s' → (∀ x, Z.fixed x → s₀.mem x = s.mem x) →
      (0 < n → (semantics t alone Z symbols start).Plus s₀ E0 s') ∧ ((semantics t alone Z symbols start).Star s₀ E0 s') ∧ ∀ x, Z.fixed x → s'.mem x = s.mem x by
    exact ⟨(h walk fun _ _ => rfl).1 pos, (h walk fun _ _ => rfl).2.2⟩
  clear walk
  intro n s₀ walk same
  induction walk with
  | done => exact ⟨fun h => absurd h (Nat.lt_irrefl _), .refl _, same⟩
  | @step s₀ s₁ s₂ c i n k hpc hi hc he quiet tail ih =>
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    have at_ : ∀ j < 4, Z.text (s₀.pc + BitVec.ofNat 32 j) ∧ s₀.pc + BitVec.ofNat 32 j ≠ Caller.address := fun j hj => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact text _ (by omega)
    have word : fetch s₀ = i.encode c := by
      rw [fetch, readBytes_congr (mem := s.mem) fun j hj => same _ (at_ j hj).1.2.1, hpc]
      exact code k _ hi
    have al : A32.aligned s₀.pc 4 = true := by
      simp only [A32.aligned, beq_iff_eq]
      rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have step : (semantics t alone Z symbols start).Step s₀ E0 s₁ := by
      refine ⟨⟨[], .instruction rfl (fun j hj => (at_ j hj).1.1) ?_ (fun c' x' e => ?_), rfl⟩, by simpa using (at_ 0 (by decide)).2⟩
      · simp only [advance, al, if_true, word, decode_encode i hc, Option.bind_some]
        exact he
      · rw [word, decode_encode i hc] at e
        cases e
        exact quiet
    obtain ⟨-, star, keep⟩ := ih fun x hx => (quiet.keep x hx).trans (same x hx)
    exact ⟨fun _ => .left step star rfl, .step step star rfl, keep⟩

theorem alone_determinate {symbols : Senv.T} {start : MState} : Backward.Determinate Eq (semantics t alone Z symbols start) where
  sd_determ := by
    rintro s _ s₁ _ s₂ ⟨⟨t₁, h₁, rfl⟩, -⟩ ⟨⟨t₂, h₂, rfl⟩, -⟩
    cases h₁ with
    | library entry => contradiction
    | instruction _ _ ex _ =>
      cases h₂ with
      | library entry => contradiction
      | instruction _ _ ex' _ => exact ⟨rfl, fun _ => Option.some.inj (ex.symm.trans ex')⟩
  silent_right h := h.symm
  silent_left h := h
  sd_initial_determ _ _ h₁ h₂ := h₁.trans h₂.symm
  sd_final_nostep := fun s _ h _ _ h' => h'.2 h.1
  sd_final_determ _ _ _ h₁ h₂ := h₁.2.trans h₂.2.symm

theorem runtime_silent {symbols : Senv.T} {start : MState} {tr : LCC.Trace}
    (h : (semantics t (runtime t Z entry) Z symbols start).Step s tr s') : tr = E0 := by
  obtain ⟨⟨e, h, rfl⟩, -⟩ := h
  cases h with
  | instruction => rfl
  | library _ run => rw [run.1]; rfl

theorem alone_single {symbols : Senv.T} {start : MState} : single_events (semantics t alone Z symbols start) := by
  rintro s _ s' ⟨⟨e, h, rfl⟩, -⟩
  cases h with
  | instruction => exact Nat.zero_le _
  | library entry => contradiction

/-- With its code in memory, the library is not needed any more. -/
theorem alone_backward {symbols : Senv.T} {start : MState} (stocked : Stocked Z entry start.mem) :
    BackwardSimulation (semantics t (runtime t Z entry) Z symbols start) (semantics t alone Z symbols start) := by
  refine Backward.forward_to_backward_simulation (M := Eq) _ _ ?_
    ⟨fun s t₁ s₁ t₂ h e => ⟨s₁, e ▸ h⟩, fun s tr s' h => by rw [runtime_silent h]; exact Nat.zero_le _⟩ alone_determinate
  refine forward_simulation_plus (fun _ => rfl) (fun s₁ s₂ => s₁ = s₂ ∧ ∀ x, Z.fixed x → s₂.mem x = start.mem x) ?_ ?_ ?_
  · intro s e
    exact ⟨s, e, rfl, fun _ _ => by rw [show s = start from e]⟩
  · rintro s _ r ⟨rfl, -⟩ h
    exact h
  · rintro s tr s' h _ ⟨rfl, same⟩
    cases runtime_silent h
    obtain ⟨⟨e, h, _⟩, ne⟩ := h
    cases h with
    | instruction own code ex quiet =>
      exact ⟨s', plus_one _ ⟨⟨[], .instruction rfl code ex quiet, rfl⟩, ne⟩, rfl, fun x hx => (quiet.keep ex x hx).trans (same x hx)⟩
    | library en run keep =>
      obtain ⟨rfl, st, hst, walk⟩ := run
      obtain ⟨st', hst', al, code, text⟩ := stocked _ _ en
      cases hst.symm.trans hst'
      have code' : Holds s.mem s.pc st.code := fun k x hx => by
        have lt := (List.getElem?_eq_some_iff.mp hx).1
        rw [readBytes_congr (mem := start.mem) fun j hj => ?_]
        · exact code k x hx
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact same _ (text _ (by omega)).1.2.1
      obtain ⟨plus, keep⟩ := walk.plus (symbols := symbols) (start := start) (stub_small hst).2 al code' text
      exact ⟨s', plus, rfl, fun x hx => (keep x hx).trans (same x hx)⟩

end LCC.ARM.A32
