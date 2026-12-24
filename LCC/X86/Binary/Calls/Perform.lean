/- Accepted images of behaving programs do run. These are the statements of
   `ImageExternal.lean`, `Allocator.lean` and `Strings.lean` in one step: a
   checker accepts, the expanded program has a behavior, and the file imports
   each function under one signature. Then no assumption about the C library is
   left: for every caller and every arena there are functions that obey the
   contract, and with them the bytes return. -/
import LCC.X86.Binary.Calls.Strings

namespace LCC.Binary.Calls

open Asm AsmexpandProof LCC.Cparser.CSemantics.Objects

/-- For every caller with an aligned stack and every arena of free memory
    there are external functions with this meaning which let the bytes run to
    the caller's return address, or up to a call of `malloc` for which the
    arena is too small. -/
def Performs (F : Service) (L : Parts) (depth : Nat) (pcs : List Nat) (tr : Trace) (n : Int32) : Prop :=
  ∀ bias s, Caller L bias depth s → (s.regs rsp).toNat % 16 = 8 → ∀ A N, Arena L bias depth A N s →
    ∀ flags : Nat → Flags, ∃ call, Obeys F L (arena A N) bias depth s call ∧ ((∃ t,
      Exec (L.Gate bias) (Popped s) (fun i => ⟨flags i,call⟩) s (loaded bias pcs) tr t ∧
        Returned (fun a => L.Owned bias a ∨ A ≤ a ∧ a < A + N) n depth s t) ∨
      Starved L bias (Popped s) (fun i => ⟨flags i,call⟩) s (loaded bias pcs) tr)

/-- Without `malloc` they always return. -/
theorem Performs.always {F L depth pcs tr n} (h : Performs F L depth pcs tr n) (plain : ∀ a sg, ¬ L.gate a "malloc" sg)
    {bias s} (caller : Caller L bias depth s) (aligned : (s.regs rsp).toNat % 16 = 8) {A N : Nat}
    (new : Arena L bias depth A N s) (flags : Nat → Flags) :
    ∃ call, Obeys F L (arena A N) bias depth s call ∧ ∃ t,
      Exec (L.Gate bias) (Popped s) (fun i => ⟨flags i,call⟩) s (loaded bias pcs) tr t ∧
        Returned (fun a => L.Owned bias a ∨ A ≤ a ∧ a < A + N) n depth s t := by
  obtain ⟨call,ho,hr⟩ := h bias s caller aligned A N new flags
  exact ⟨call,ho,hr.resolve_right fun ⟨_,_,_,_,_,_,_,_,_,⟨a,sg,hg,_⟩,_⟩ => plain a sg hg⟩

/-- Programs with `printf`, `malloc` and `free`, accepted without a run. -/
theorem checkImageRaw_performs {H name p exe} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageRaw H name p exe = true) (hi : shareable (Image.imports ⟨name,p,exe⟩) = true)
    (hb : ProgramBehaves (Raw.semantics (Open.meaning Console.library) H p) (.Terminates tr n))
    (hd : External.Enough (Open.meaning Console.library) p depth H) :
    ∃ pcs, Answers (Open.meaning Console.library) (Image.parts ⟨name,p,exe⟩) depth pcs tr n ∧
      Performs (Open.meaning Console.library) (Image.parts ⟨name,p,exe⟩) depth pcs tr n := by
  obtain ⟨pcs,h⟩ := checkImageRaw_answers hc hb hd
  exact ⟨pcs,h,fun _ _ caller aligned _ _ new flags => h.allocator hi caller aligned new flags⟩

/-- The same with guarded lines. -/
theorem checkImageRawWith_performs {H name p exe fuel} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageRawWith (Open.meaning Console.library) H name p exe fuel = some depth)
    (hi : shareable (Image.imports ⟨name,p,exe⟩) = true)
    (hb : ProgramBehaves (Raw.semantics (Open.meaning Console.library) H p) (.Terminates tr n)) :
    ∃ pcs, Answers (Open.meaning Console.library) (Image.parts ⟨name,p,exe⟩) depth pcs tr n ∧
      Performs (Open.meaning Console.library) (Image.parts ⟨name,p,exe⟩) depth pcs tr n := by
  obtain ⟨pcs,h⟩ := checkImageRawWith_terminates hc hb
  exact ⟨pcs,h,fun _ _ caller aligned _ _ new flags => h.allocator hi caller aligned new flags⟩

/-- Programs whose library functions also write memory. -/
theorem checkImageWrites_performs {H name p exe fuel} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageWrites Strings.console H name p exe fuel = some depth)
    (hi : composable (Image.imports ⟨name,p,exe⟩) = true)
    (hb : ProgramBehaves (Strict.semantics (Open.change Strings.console) H p) (.Terminates tr n)) :
    ∃ pcs, Answers (.writes Strings.console) (Image.parts ⟨name,p,exe⟩) depth pcs tr n ∧
      Performs (.writes Strings.console) (Image.parts ⟨name,p,exe⟩) depth pcs tr n := by
  obtain ⟨pcs,h⟩ := checkImageWrites_terminates hc hb
  exact ⟨pcs,h,fun _ _ caller aligned _ _ new flags => h.strings hi caller aligned new flags⟩

/-! ## Callers with an arena exist -/

/-- Acceptance alone supplies a caller and an arena of any size above it. -/
theorem Parts.Lists.arranged {L : Parts} {p T V} (hL : L.Lists p T V) (h : Linked p T V)
    {bias depth sp ra A N : Nat} (still : L.fixed → bias = 0) (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp)
    (above : sp + 8 ≤ A) (size : 16 ≤ N) (high : A + N < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Caller L bias depth s' ∧ Arena L bias depth A N s' ∧ (s'.regs rsp).toNat = sp ∧
      BitVec.ofNat 64 (read s'.mem sp 8) = BitVec.ofNat 64 ra := by
  obtain ⟨f,hf,hid,_⟩ := h.main
  let s₁ : State := { s with mem := write s.mem A (digits 8 (A+16)) }
  have hsp : ((callerState (pieces T V bias) f.addr bias sp ra s₁).regs rsp).toNat = sp := by
    rw [callerState_rsp, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hret := callerState_return (P := pieces T V bias) (main := f.addr) (bias := bias) (sp := sp) (ra := ra) (s := s₁)
    (by omega) hra
  rw [hsp] at hret
  refine ⟨callerState (pieces T V bias) f.addr bias sp ra s₁,
    hL.caller.mpr ⟨still,h.caller hf hid (fun f hf hx => still (hL.fixed f hf hx)) low room (by omega)⟩,?_,hsp,hret⟩
  constructor
  · omega
  · exact size
  · exact high
  · refine (read_congr (mm := s₁.mem) fun i hi => ?_).trans (read_digits (by omega))
    change write _ _ _ _ = _
    rw [write_other (.inr (by simp only [digits_length]; omega))]
    unfold image
    split
    · next y hy =>
      have cy := of_decide_eq_true (List.find?_some (p := covers bias (A+i)) hy)
      have := h.high (List.mem_of_find?_eq_some hy)
      omega
    · rfl
  · rw [hsp]
    exact .inr above
  · intro x a xs h1 _ hx
    obtain ⟨g,hg,hx⟩ := (hL.code a xs).mp hx
    have := h.high (bias := bias) (mem_function hg hx)
    dsimp only at this
    omega
  · rintro x h1 _ ⟨a,xs,hx,_,h4⟩
    obtain ⟨v,hv,rfl,rfl⟩ := (hL.data bias still a xs).mp hx
    have := h.high (mem_variable (T := T) (bias := bias) hv)
    dsimp only at this
    omega

theorem checkImageServed_arranged {F H name p exe fuel k} (hc : checkImageServed F H name p exe fuel = some k)
    {bias depth sp ra A N : Nat} (still : (Image.parts ⟨name,p,exe⟩).fixed → bias = 0) (low : bias ≤ 2^45)
    (room : 2^46 + depth ≤ sp) (above : sp + 8 ≤ A) (size : 16 ≤ N) (high : A + N < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Caller (Image.parts ⟨name,p,exe⟩) bias depth s' ∧ Arena (Image.parts ⟨name,p,exe⟩) bias depth A N s' ∧
      (s'.regs rsp).toNat = sp ∧ BitVec.ofNat 64 (read s'.mem sp 8) = BitVec.ofNat 64 ra := by
  obtain ⟨_,_,_,T,V,h,_⟩ := checkImageServed_sound hc
  exact h.lists.arranged h.toLinked still low room above size high hra s

end LCC.Binary.Calls
