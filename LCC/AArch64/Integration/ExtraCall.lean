/-
  Builtins that count zeros, in the model of the library for proofs about C
  text (`ObjectBuiltin`) and in the semantics for machine code
  (`ExtraBuiltins`). The model has no answer for a count in 0, and none for
  the other builtins of `ExtraBuiltins`. Where it has one, they agree.
-/
import LCC.AArch64.ExtraBuiltins
import LCC.AArch64.Cfrontend.C2CObjectFunction

namespace LCC.AArch64.Integration
open Cparser.CSemantics Cparser.CSemantics.Objects

variable {w : Nat}

/-! ## Counting -/

theorem clz_log2 {x : BitVec w} (h : x ≠ 0#w) : w - 1 - Nat.log2 x.toNat = x.clz.toNat ∧ Nat.log2 x.toNat < w := by
  have pos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h'
    · exact absurd (Subsingleton.elim _ _) h
    · exact h'
  have low := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero pos h
  have high := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  have ne : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  have lt : x.clz.toNat < w := by
    rcases Nat.lt_or_ge x.clz.toNat w with lt | ge
    · exact lt
    · rw [Nat.sub_eq_zero_of_le ge] at high
      omega
  have e : Nat.log2 x.toNat = w - 1 - x.clz.toNat :=
    (Nat.log2_eq_iff ne).mpr ⟨low, by rwa [show w - 1 - x.clz.toNat + 1 = w - x.clz.toNat by omega]⟩
  omega

theorem ctz_find {x : BitVec w} {i : Nat} (h : (List.range w).find? x.toNat.testBit = some i) : x.reverse.clz.toNat = i := by
  obtain ⟨bit, inside, before⟩ := List.find?_range_eq_some.mp h
  rw [BitVec.testBit_toNat] at bit
  have ne : x ≠ 0#w := by rintro rfl; simp at bit
  have last := BitVec.getLsbD_true_ctz_of_ne_zero ne
  have first := fun j => BitVec.getLsbD_false_of_lt_ctz (x := x) (i := j)
  rw [BitVec.ctz_eq_reverse_clz] at last
  simp only [BitVec.ctz_eq_reverse_clz] at first
  rcases Nat.lt_trichotomy x.reverse.clz.toNat i with lt | e | gt
  · have := before _ lt
    rw [BitVec.testBit_toNat, last] at this
    contradiction
  · exact e
  · rw [first i gt] at bit
    contradiction

theorem leading_clz {x : BitVec w} {a : Answer} (h : leading w x.toNat = .done a) :
    a = { value := .Vint (x.clz.setWidth 32) } := by
  unfold leading at h
  split at h
  · cases h
  · rename_i ne
    obtain ⟨e, lt⟩ := clz_log2 (x := x) fun e => ne (by rw [e]; simp)
    cases h
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [show ((w : Int) - 1 - (Nat.log2 x.toNat : Int)) = ((w - 1 - Nat.log2 x.toNat : Nat) : Int) by omega, e]
    change (BitVec.ofInt 32 _).toNat = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_setWidth]

theorem trailing_ctz {x : BitVec w} {a : Answer} (h : trailing w x.toNat = .done a) :
    a = { value := .Vint (x.reverse.clz.setWidth 32) } := by
  unfold trailing at h
  split at h
  · rename_i i hi
    cases h
    congr 2
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofInt 32 _).toNat = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_setWidth, ctz_find hi]
  · cases h

/-! ## Calls -/

variable [abi : ABI]

/-- A library that has no functions with the names of builtins. -/
def Plain (L : Library) : Prop := ∀ name ∈ extraBuiltins.map Prod.fst, ∀ sg args, L name sg args = .fail

omit abi in
theorem answered {r : Reader Answer} {vs : List Val} {m : Mem} {a : Answer} {Y : Log} (h : r.run vs m = some (a, Y))
    (pure : ∀ i o k, r ≠ .read i o k) : r = .done a ∧ Y = [] := by
  cases r with
  | done => cases h; exact ⟨rfl, rfl⟩
  | fail => cases h
  | read i o k => exact absurd rfl (pure i o k)

omit abi in
theorem leading_pure (w n : Nat) : ∀ i o k, leading w n ≠ .read i o k := by
  intro i o k
  unfold leading
  split <;> simp

omit abi in
theorem trailing_pure (w n : Nat) : ∀ i o k, trailing w n ≠ .read i o k := by
  intro i o k
  unfold trailing
  split <;> simp

theorem extra_call {L : Library} (plain : Plain L) {name : String} {sg : Signature} {b : ExtraBuiltin}
    (hb : ExtraBuiltin.lookup name sg = some b) {vs : List Val} {m m' : Mem} {v : Val} {X : Log}
    (call : L.builtins.model name sg vs m = some (v, m', X)) : X = [] ∧ m' = m ∧ b.sem.bs_sem vs = some v := by
  obtain ⟨as, a, Y, has, run, -, rfl, rfl, rfl⟩ := Library.model_iff.mp call
  have mem := lookup_builtin_mem hb
  have known : lookup_builtin_function name sg = none := ExtraBuiltin.unknown hb
  have fails := plain name (List.mem_map.mpr ⟨_, mem, rfl⟩) sg as
  have value : ∀ {ws}, as.mapM Arg.value = some ws → vs = ws := fun h => (args_value has h).symm
  simp only [Library.builtins, known, fails] at run
  simp only [extraBuiltins, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    first
    | rw [if_pos (by decide)] at run
    | rw [if_neg (by decide)] at run; cases run
  all_goals
    rcases as with _ | ⟨_ | n | n | n | n, _ | _⟩ <;> try cases run
  all_goals
    cases value rfl
    first
    | exact ⟨rfl, rfl, rfl⟩
    | obtain ⟨h, rfl⟩ := answered run (leading_pure _ _)
      cases leading_clz h
      exact ⟨rfl, rfl, rfl⟩
    | obtain ⟨h, rfl⟩ := answered run (trailing_pure _ _)
      cases trailing_ctz h
      exact ⟨rfl, rfl, rfl⟩

end LCC.AArch64.Integration
