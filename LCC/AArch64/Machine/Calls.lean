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

/-- The state after a call that returns `r`. -/
def answer (s : MState) (r : Int32) : MState := { s with x := upd s.x 0 (r.setWidth 64), pc := s.x 30 }

def runCall : ExternalFunction → MState → Trace → MState → Prop
  | .EF_external name sg, s, t, s' => isCall sg = true ∧ ∃ r : Int32,
      t = [.Event_syscall name ((intArgs s sg.sig_args.length).map .EVint) (.EVint r)] ∧ s' = answer s r
  | _, _, _, _ => False

def systemCalls (r : Loading) : Library := ⟨r.entry, runCall⟩

/-! ## Arguments -/

variable {A : Place} {fixed : Address → Prop} {rs rs' : Regset} {m m₁ m' : Mem} {s s' : MState} {ge : Genv}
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

theorem call_arguments {sg : Signature} (h : isCall sg = true) :
    loc_arguments abi sg = ((int_param_regs.take sg.sig_args.length).map .R).map .One := by
  simp only [isCall, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨ints, len⟩, -⟩, va⟩ := h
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

theorem call_values {sg : Signature} {l : List Int32} (h : isCall sg = true) (regs : Regs A rs s)
    (hargs : extcall_arguments abi rs m sg (l.map .Vint)) : l = intArgs s sg.sig_args.length := by
  have len : sg.sig_args.length ≤ 8 := by
    simp only [isCall, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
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

/-- Bytes of which the program says nothing may hold anything. -/
theorem MemRel.yield {sp : Val} (rel : MemRel A m s.mem) (lay : Layout A fixed m) (h : Expanded.yield sp m = some m₁) :
    MemRel A m₁ s.mem ∧ Layout A fixed m₁ := by
  unfold Expanded.yield at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i b ofs _
  have acc := Mem.storebytes_access _ _ _ _ _ h
  have contents := Mem.storebytes_mem_contents _ _ _ _ _ h
  have perm : ∀ b o p, Mem.perm m₁ b o .Cur p ↔ Mem.perm m b o .Cur p := by
    intro b o p; unfold Mem.perm; rw [acc]
  refine ⟨?_, lay.congr perm⟩
  intro b' o a ha hp
  rw [perm] at hp
  unfold cell
  rw [contents]
  by_cases hb : b' = b
  · subst hb
    rw [PMap.gss]
    by_cases inside : 0 ≤ o ∧ o < ((POfs.unsigned ofs).toNat : Int)
    · obtain ⟨k, rfl⟩ : ∃ k : Nat, o = 0 + (k : Int) := ⟨o.toNat, by omega⟩
      rw [setN_get _ _ _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
      trivial
    · rw [Mem.setN_outside _ _ _ _ (by rw [List.length_replicate]; omega)]
      exact rel _ _ _ ha hp
  · rw [PMap.gso _ _ _ _ hb]
    exact rel _ _ _ ha hp

/-! ## The library -/

theorem Regs.answer {sg : Signature} (h : Regs A rs s) (res : sg.sig_res = .Xint) (r : Int32) :
    Regs A (set_pair (loc_external_result sg) (.Vint r) (undef_caller_save_regs rs)) (answer s r) := by
  have loc : loc_external_result sg = .One (.IR .X0) := by
    simp [loc_external_result, loc_result, proj_sig_res, res, proj_xtype, map_rpair, preg_of]
  have undef : Regs A (undef_caller_save_regs rs) s := by
    constructor
    · intro x; simp only [undef_caller_save_regs]; split <;> (try split) <;> first | exact h.x x | trivial
    · intro x; simp only [undef_caller_save_regs]; split <;> (try split) <;> first | exact h.d x | trivial
    · exact h.sp
    · constructor <;> intro _ h <;> cases h
  rw [loc]
  exact (undef.setX .X0 (Rep.int r)).congr (fun _ _ _ => rfl) rfl rfl rfl rfl

attribute [local instance] externalCalls

/-- The program declares no builtin function. -/
def onlyCalls (p : Asm.Program) : Bool :=
  (externals (LCC.Genv.globalenv p)).all fun (_, ef) => ef matches .EF_external ..

/-- The library does what the semantics of system calls says. -/
theorem systemCalls_faithful {p : Asm.Program} (r : Loading) (abi : Archi.AbiKind) (fixed : Address → Prop) (img : Image)
    (size : Int) (h : onlyCalls p = true) : Faithful abi fixed img (systemCalls r) size p := by
  refine ⟨?_, ?_, ?_⟩
  · intro A rs m m₁ m' s b ef args res t _ st world al pc hf ha hargs hy hext
    have ok := List.all_eq_true.mp h _ (mem_externals hf)
    cases ef <;> try contradiction
    rename_i name sg
    cases (show Sem name sg _ _ _ _ _ _ from hext) with
    | intro l r _ call len =>
      refine ⟨A, answer s r, fun _ _ h => h, ⟨call, r, ?_, rfl⟩, rfl, fun _ _ => rfl, ?_⟩
      · rw [call_values call st.regs hargs]
      · obtain ⟨mem, lay⟩ := st.mem.yield st.layout hy
        exact ⟨st.regs.answer (isCall_result call) r, mem, lay⟩
  · intro ef s s₁ s₂ t₁ t₂ h₁ h₂
    cases ef <;> try contradiction
    obtain ⟨-, r₁, rfl, rfl⟩ := h₁
    obtain ⟨-, r₂, rfl, rfl⟩ := h₂
    exact ⟨.match_traces_syscall _ _ _ _ trivial trivial rfl, fun e => by cases e; rfl⟩
  · intro ef s s' t h
    cases ef <;> try contradiction
    obtain ⟨-, r, rfl, -⟩ := h
    exact Nat.le_refl _

end LCC.AArch64.Machine
