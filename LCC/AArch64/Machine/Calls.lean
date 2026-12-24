/-
  System calls on the machine: a library for programs whose external
  functions have the semantics of `SystemCalls`. A call reads its arguments
  from the registers, shows them to the environment, and puts the answer into
  W0. The library is proved to be faithful, so programs of this kind run on
  the machine without any premise on the surroundings.
-/
import LCC.AArch64.Machine.Loader
import LCC.AArch64.SystemCalls

namespace LCC.AArch64.Machine
open Asm SystemCalls

/-- The first `n` integer arguments of a call. -/
def intArgs (s : MState) (n : Nat) : List Int32 := (List.range n).map fun i => (s.x (BitVec.ofNat 5 i)).setWidth 32

/-- The register that holds the result `v`; without a result it is unchanged. -/
def result (v : Val) (w : BitVec 64) : BitVec 64 :=
  match v with
  | .Vint n => n.setWidth 64
  | _ => w

/-- The state after a call with result `v`. -/
def answer (s : MState) (v : Val) : MState := { s with x := upd s.x 0 (result v (s.x 0)), pc := s.x 30 }

def runCall : ExternalFunction → MState → Trace → MState → Prop
  | .EF_external name sg, s, t, s' => ∃ sv r, service name sg = some sv ∧
      t = [.Event_syscall name ((sv.shown (intArgs s sg.sig_args.length)).map .EVint) (.EVint r)] ∧
      s' = answer s (sv.value (intArgs s sg.sig_args.length) r)
  | _, _, _, _ => False

def systemCalls (r : Loading) : Library := ⟨r.entry, runCall⟩

/-! ## Arguments -/

variable {A : Place} {zones : Zones} {rs rs' : Regset} {m m₁ m' : Mem} {s s' : MState} {ge : Genv}
  {abi : Archi.AbiKind} {b : Block}

theorem int_locations {l : List Xtype} {regs : List Mreg} (h : l.all (· == .Xint) = true) (len : l.length ≤ regs.length)
    {fixed : Int} (hf : (l.length : Int) ≤ fixed) (fr : List Mreg) (ofs : Int) :
    loc_arguments_rec abi (l.map proj_xtype) fixed ⟨regs, fr, ofs⟩ = (regs.take l.length).map .R := by
  induction l generalizing regs fixed with
  | nil => simp [loc_arguments_rec]
  | cons x l ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    cases regs with
    | nil => simp at len
    | cons r regs =>
      simp only [List.length_cons] at len hf
      simp only [List.map_cons, loc_arguments_rec, next_arg, proj_xtype, float_arg]
      rw [if_neg (by omega)]
      simp only [Bool.false_eq_true, if_false, List.length_cons, List.take_succ_cons, List.map_cons]
      rw [ih h (by omega) (by omega)]

/-- Few arguments, all of type `int`. -/
def Simple (sg : Signature) : Prop :=
  sg.sig_args.all (· == .Xint) = true ∧ sg.sig_args.length ≤ 8 ∧ sg.sig_cc.cc_vararg = none

theorem call_arguments {sg : Signature} (h : Simple sg) :
    loc_arguments abi sg = ((int_param_regs.take sg.sig_args.length).map .R).map .One := by
  obtain ⟨ints, len, va⟩ := h
  unfold loc_arguments arg_locations start proj_sig_args
  rw [int_locations ints (by simpa [int_param_regs] using len)]
  simp only [fixed_arguments, va]
  cases abi <;> exact Int.le_refl _

theorem register_arguments {f : Mreg → Val} {sp : Val} {regs : List Mreg} {vs : List Val}
    (h : ListForall2 (Mach.ExtcallArgPair f m sp) ((regs.map Loc.R).map .One) vs) : vs = regs.map f := by
  induction regs generalizing vs with
  | nil => cases h; rfl
  | cons r regs ih =>
    cases h with
    | cons hv hl =>
      rw [ih hl]
      cases hv with
      | extcall_arg_one _ _ hv => cases hv; rfl

theorem call_values {sg : Signature} {l : List Int32} (h : Simple sg) (regs : Regs A rs s)
    (hargs : extcall_arguments abi rs m sg (l.map .Vint)) : l = intArgs s sg.sig_args.length := by
  have len := h.2.1
  unfold extcall_arguments Mach.extcall_arguments at hargs
  rw [call_arguments h] at hargs
  have e := register_arguments hargs
  have hl : l.length = sg.sig_args.length := by
    have := congrArg List.length e
    simpa [int_param_regs, Nat.min_eq_left len] using this
  refine List.ext_getElem (by simp [intArgs, hl]) fun i h₁ h₂ => ?_
  have hi : i < 8 := by omega
  have v : some (Val.Vint l[i]) = (int_param_regs.map (rs ∘ preg_of))[i]? := by
    have := congrArg (·[i]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, Option.map_some, List.getElem?_take] at this
    rw [if_pos (by omega)] at this
    rw [this, List.getElem?_map]
  simp only [intArgs, List.getElem_map, List.getElem_range]
  have rep : ∀ r, Val.Vint l[i] = rs (.IR r) → (s.x (xr r)).setWidth 32 = l[i] := by
    intro r e
    have := regs.x r
    rw [← e] at this
    exact this
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    omega
  all_goals exact (rep _ (Option.some.inj v)).symm

/-! ## The stack below the stack pointer -/

/-- The only bytes of memory that differ are up to `n` bytes below the stack
    pointer. -/
def Scratch (n : Nat) (s : MState) (mem : Memory) : Prop :=
  ∀ x, (∀ k, 0 < k → k ≤ n → x ≠ s.sp - BitVec.ofNat 64 k) → mem x = s.mem x

/-- Bytes of which the program says nothing may hold anything. -/
theorem MemRel.yield {sp : Val} {n : Nat} {mem : Memory} (rel : MemRel A m s.mem) (lay : Layout A zones m)
    (hsp : Rep A sp s.sp) (h : Expanded.yield sp m = some m₁) (hn : (n : Int) ≤ Expanded.libraryStack)
    (scratch : Scratch n s mem) : MemRel A m₁ mem ∧ Layout A zones m₁ ∧
      ∀ k, 0 < k → k ≤ n → zones.readable (s.sp - BitVec.ofNat 64 k) ∧ zones.writable (s.sp - BitVec.ofNat 64 k) := by
  unfold Expanded.yield at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i b ofs room
  obtain ⟨a, ha, hsp⟩ := hsp
  have acc := Mem.storebytes_access _ _ _ _ _ h
  have contents := Mem.storebytes_mem_contents _ _ _ _ _ h
  have range := Mem.storebytes_range_perm _ _ _ _ _ h
  have perm : ∀ b o p, Mem.perm m₁ b o .Cur p ↔ Mem.perm m b o .Cur p := by
    intro b o p; unfold Mem.perm; rw [acc]
  have own : ∀ k : Nat, 0 < k → k ≤ n → Mem.perm m b (POfs.unsigned ofs - k) .Cur .Writable ∧
      s.sp - BitVec.ofNat 64 k = a + BitVec.ofInt 64 (POfs.unsigned ofs - k) := by
    intro k pos le
    refine ⟨range _ ?_, ?_⟩
    · rw [List.length_replicate]; omega
    · rw [hsp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      congr 1
      have small : ofs.toNat < 2 ^ 64 := ofs.isLt
      have u : POfs.unsigned ofs = (ofs.toNat : Int) := rfl
      have limit : Expanded.libraryStack = 65536 := rfl
      have le' : k ≤ ofs.toNat := by omega
      have e : POfs.unsigned ofs - (k : Int) = ((ofs.toNat - k : Nat) : Int) := by omega
      rw [e, BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  have other : ∀ x, (∀ k : Nat, 0 < k → k ≤ n → x ≠ a + BitVec.ofInt 64 (POfs.unsigned ofs - k)) → mem x = s.mem x :=
    fun x hx => scratch x fun k pos le => by rw [(own k pos le).2]; exact hx k pos le
  refine ⟨?_, lay.congr perm, ?_⟩
  · intro b' o a' nonneg ha' hp
    rw [perm] at hp
    unfold cell
    rw [contents]
    by_cases inside : b' = b ∧ 0 ≤ o ∧ o < ((POfs.unsigned ofs).toNat : Int)
    · obtain ⟨rfl, low, high⟩ := inside
      rw [PMap.gss]
      obtain ⟨k, rfl⟩ : ∃ k : Nat, o = 0 + (k : Int) := ⟨o.toNat, by omega⟩
      rw [setN_get _ _ _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
      trivial
    · have value := rel _ _ _ nonneg ha' hp
      rw [other]
      · by_cases hb : b' = b
        · subst hb
          simp only [true_and] at inside
          rw [PMap.gss, Mem.setN_outside _ _ _ _ (by rw [List.length_replicate]; omega)]
          exact value
        · rw [PMap.gso _ _ _ _ hb]
          exact value
      · intro k pos le e
        have writable := (own k pos le).1
        have p₁ := Mem.perm_implies _ _ _ _ _ .Nonempty hp (by constructor)
        have p₂ := Mem.perm_implies _ _ _ _ _ .Nonempty writable (by constructor)
        have low₂ : 0 ≤ POfs.unsigned ofs - (k : Int) := by
          have limit : Expanded.libraryStack = 65536 := rfl
          omega
        obtain ⟨_, h₁, -, high₁⟩ := lay.placed _ _ (by omega) p₁
        cases h₁.symm.trans ha'
        obtain ⟨_, h₂, -, high₂⟩ := lay.placed _ _ (by omega) p₂
        cases h₂.symm.trans ha
        have e := congrArg BitVec.toNat e
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofInt] at e
        have e : (a'.toNat : Int) + o = a.toNat + (POfs.unsigned ofs - k) := by omega
        by_cases hb : b' = b
        · subst hb
          cases ha.symm.trans ha'
          simp only [true_and] at inside
          omega
        · exact lay.apart _ _ _ _ _ _ hb nonneg low₂ p₁ p₂ ha' ha e
  · intro k pos le
    have low : 0 ≤ POfs.unsigned ofs - (k : Int) := by
      have limit : Expanded.libraryStack = 65536 := rfl
      omega
    rw [(own k pos le).2]
    exact ⟨lay.readable _ _ _ low (Mem.perm_implies _ _ _ _ _ _ (own k pos le).1 (by constructor)) ha,
      lay.writable _ _ _ low (own k pos le).1 ha⟩

/-! ## Results -/

/-- What the calling convention protects. -/
structure Kept (s s' : MState) : Prop where
  x : ∀ r c, mreg_of (.IR r) = some c → is_callee_save c = true → s'.x (xr r) = s.x (xr r)
  d : ∀ r c, mreg_of (.FR r) = some c → is_callee_save c = true → s'.d (dr r) = s.d (dr r)
  sp : s'.sp = s.sp

theorem Regs.answered {sg : Signature} {v : Val} (h : Regs A rs s) (kept : Kept s s')
    (loc : loc_external_result sg = .One (.IR .X0)) (hv : Rep A v (s'.x 0)) :
    Regs A (set_pair (loc_external_result sg) v (undef_caller_save_regs rs)) s' := by
  rw [loc]
  constructor
  · intro x
    by_cases e : x = .X0
    · subst e; exact hv
    · have e' : Preg.IR x ≠ .IR .X0 := fun h => e (Preg.IR.inj h)
      simp only [set_pair, Asm.set, e', if_false, undef_caller_save_regs]
      split <;> (try split) <;> first | trivial | skip
      rename_i c hc _ save
      rw [kept.x _ _ hc save]
      exact h.x x
  · intro x
    simp only [set_pair, Asm.set, reduceCtorEq, if_false, undef_caller_save_regs]
    split <;> (try split) <;> first | trivial | skip
    rename_i c hc _ save
    rw [kept.d _ _ hc save]
    exact h.d x
  · simp only [set_pair, Asm.set, reduceCtorEq, if_false, undef_caller_save_regs]
    rw [kept.sp]
    exact h.sp
  · constructor <;> intro _ h <;> cases h

theorem Regs.returned {sg : Signature} {v : Val} (h : Regs A rs s) (kept : Kept s s')
    (res : sg.sig_res = .Xint ∨ sg.sig_res = .Xvoid) (hv : Rep A v (s'.x 0)) :
    Regs A (set_pair (loc_external_result sg) v (undef_caller_save_regs rs)) s' := by
  refine h.answered kept ?_ hv
  rcases res with res | res <;>
    simp [loc_external_result, loc_result, proj_sig_res, res, proj_xtype, map_rpair, preg_of]

theorem Kept.answer (s : MState) (v : Val) : Kept s (answer s v) := by
  refine ⟨fun r c hc save => ?_, fun _ _ _ _ => rfl, rfl⟩
  have ne : xr r ≠ 0 := by
    intro e
    have : r = .X0 := xr_inj e
    subst this
    cases hc
    contradiction
  exact if_neg ne

/-! ## The library -/

attribute [local instance] externalCalls

/-- The program declares no builtin function. -/
def onlyCalls (p : Asm.Program) : Bool :=
  (externals (LCC.Genv.globalenv p)).all fun
    | (_, .EF_external name sg) => (ExtraBuiltin.lookup name sg).isNone
    | _ => false

theorem extra_faithful (p : Asm.Program) : KnowsExtra p := by
  intro _ _ name sg _ _ x _ _ h _ _ _ _ _ _ call
  rwa [show externalCalls.external_functions_sem name sg = x.Sem from function_extra h] at call

/-- The library does what the semantics of system calls says. -/
theorem systemCalls_faithful [Caller] {p : Asm.Program} (r : Loading) (abi : Archi.AbiKind) (zones : Zones) (img : Image)
    (size : Int) (h : onlyCalls p = true) : Faithful abi zones img (systemCalls r) size p := by
  refine ⟨?_, ?_, ?_, extra_faithful p⟩
  · intro A rs m m₁ m' s b ef args res t _ st world al pc hf ha hargs hy hext
    have ok := List.all_eq_true.mp h _ (mem_externals hf)
    cases ef <;> try contradiction
    rename_i name sg
    have plain := Option.isNone_iff_eq_none.mp ok
    have hext : function name sg _ _ _ _ _ _ := hext
    rw [function_call plain] at hext
    cases hext with
    | intro sv l r _ call len =>
      cases call_values (service_args call) st.regs hargs
      refine ⟨A, answer s (sv.value _ r), fun _ _ h => h, ⟨sv, r, call, rfl, rfl⟩, rfl, fun _ _ => rfl, ?_⟩
      · obtain ⟨mem, lay, -⟩ := st.mem.yield (n := 0) st.layout st.regs.sp hy (by decide) fun _ _ => rfl
        have value := service_value call (intArgs s sg.sig_args.length) r
        refine ⟨st.regs.returned (.answer s _) (value.imp (·.1) (·.1)) ?_, mem, lay⟩
        rcases value with ⟨-, n, e⟩ | ⟨-, e⟩ <;> rw [e]
        · exact Rep.int n
        · trivial
  · intro ef s s₁ s₂ t₁ t₂ h₁ h₂
    cases ef <;> try contradiction
    obtain ⟨sv, r₁, ok₁, rfl, rfl⟩ := h₁
    obtain ⟨sv', r₂, ok₂, rfl, rfl⟩ := h₂
    cases ok₁.symm.trans ok₂
    exact ⟨match_answers, fun e => by cases e; rfl⟩
  · intro ef s s' t h
    cases ef <;> try contradiction
    obtain ⟨_, _, _, rfl, -⟩ := h
    exact Nat.le_refl _

end LCC.AArch64.Machine
