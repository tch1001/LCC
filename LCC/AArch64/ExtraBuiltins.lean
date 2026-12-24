/-
  Builtins of AArch64 to which CompCert gives no meaning. In its semantics
  they are external functions of which nothing is known.

  `ExtraBuiltin.sem` says what the code for them computes, as functions of
  numbers. For the names see `extraBuiltins`. Counting the zeros of 0 gives the
  number of bits. The names of the fused operations are those of ARM:

    fmadd   x * y + z        fnmadd  -(x * y) - z
    fmsub   z - x * y        fnmsub  x * y - z

  `ExtraBuiltin.Sem` is this meaning as an external call. A semantics of
  external functions that uses it for these names (`SystemCalls` does) makes
  compiled programs with these builtins correct down to machine words.
-/
import LCC.AArch64.Events

namespace LCC.AArch64

inductive ExtraBuiltin where
  | clz (sz : Bool) | cls (sz : Bool) | ctz (sz : Bool)
  | fmadd | fmsub | fnmadd | fnmsub | fmax | fmin
  | membar | nop
  deriving DecidableEq

/-- `true` stands for 64 bits. -/
def extraBuiltins : List (String × ExtraBuiltin) :=
  [("__builtin_clz", .clz false), ("__builtin_clzl", .clz true), ("__builtin_clzll", .clz true),
   ("__builtin_cls", .cls false), ("__builtin_clsl", .cls true), ("__builtin_clsll", .cls true),
   ("__builtin_ctz", .ctz false), ("__builtin_ctzl", .ctz true), ("__builtin_ctzll", .ctz true),
   ("__builtin_fmadd", .fmadd), ("__builtin_fmsub", .fmsub), ("__builtin_fnmadd", .fnmadd), ("__builtin_fnmsub", .fnmsub),
   ("__builtin_fmax", .fmax), ("__builtin_fmin", .fmin),
   ("__builtin_membar", .membar), ("__builtin_nop", .nop)]

/-! ## Operations -/

/-- The bits after the sign that are equal to it. -/
def leadingSigns {w : Nat} (n : BitVec w) : BitVec w :=
  (n ^^^ (n.sshiftRight 1)).clz - 1#w

/-- `z + x * y` with one rounding, for FMADD and its negated forms. -/
def fused64 (negProduct negAddend : Bool) (x y z : Float) : Float :=
  FP64.fma (if negProduct then Float.neg x else x) y (if negAddend then Float.neg z else z)

/-- FMAX and FMIN. If an operand is not a number, the result is that of an
    addition. Of two zeros the maximum is positive and the minimum negative. -/
def extreme64 (max : Bool) (x y : Float) : Float :=
  if !Float.ordered x y then FP64.add x y
  else if Float.cmp .Cgt x y then (if max then x else y)
  else if Float.cmp .Clt x y then (if max then y else x)
  else Float.of_bits (if max then Float.to_bits x &&& Float.to_bits y else Float.to_bits x ||| Float.to_bits y)

namespace ExtraBuiltin

def sig : ExtraBuiltin → Signature
  | .clz false | .cls false | .ctz false => ⟨[.Xint], .Xint, cc_default⟩
  | .clz true | .cls true | .ctz true => ⟨[.Xlong], .Xint, cc_default⟩
  | .fmadd | .fmsub | .fnmadd | .fnmsub => ⟨[.Xfloat, .Xfloat, .Xfloat], .Xfloat, cc_default⟩
  | .fmax | .fmin => ⟨[.Xfloat, .Xfloat], .Xfloat, cc_default⟩
  | .membar | .nop => ⟨[], .Xvoid, cc_default⟩

/-- No arguments and no result. -/
def nothing : builtin_sem .Xvoid where
  bs_sem vl := match vl with
    | [] => some .Vundef
    | _ => none
  bs_well_typed vl := by cases vl <;> trivial
  bs_inject j vl vl' h := by
    cases h
    · exact .val_inject_undef _
    · trivial

def sem : (b : ExtraBuiltin) → builtin_sem b.sig.sig_res
  | .clz false => mkbuiltin_n1t .Tint .Xint fun (n : Int32) => n.clz
  | .clz true => mkbuiltin_n1t .Tlong .Xint fun (n : Int64) => n.clz.setWidth 32
  | .cls false => mkbuiltin_n1t .Tint .Xint fun (n : Int32) => leadingSigns n
  | .cls true => mkbuiltin_n1t .Tlong .Xint fun (n : Int64) => (leadingSigns n).setWidth 32
  | .ctz false => mkbuiltin_n1t .Tint .Xint fun (n : Int32) => n.reverse.clz
  | .ctz true => mkbuiltin_n1t .Tlong .Xint fun (n : Int64) => n.reverse.clz.setWidth 32
  | .fmadd => mkbuiltin_n3t .Tfloat .Tfloat .Tfloat .Xfloat (fused64 false false)
  | .fmsub => mkbuiltin_n3t .Tfloat .Tfloat .Tfloat .Xfloat (fused64 true false)
  | .fnmadd => mkbuiltin_n3t .Tfloat .Tfloat .Tfloat .Xfloat (fused64 true true)
  | .fnmsub => mkbuiltin_n3t .Tfloat .Tfloat .Tfloat .Xfloat (fused64 false true)
  | .fmax => mkbuiltin_n2t .Tfloat .Tfloat .Xfloat (extreme64 true)
  | .fmin => mkbuiltin_n2t .Tfloat .Tfloat .Xfloat (extreme64 false)
  | .membar | .nop => nothing

/-- The builtin with this name and this type. -/
def lookup (name : String) (sg : Signature) : Option ExtraBuiltin := lookup_builtin sig name sg extraBuiltins

theorem _root_.LCC.AArch64.lookup_builtin_mem {A : Type} {sig_of : A → Signature} {name : String} {sg : Signature} {b : A}
    {l : List (String × A)} (h : lookup_builtin sig_of name sg l = some b) : (name, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨n, c⟩ := x
    simp only [lookup_builtin] at h
    split at h
    · rename_i e
      cases h
      rw [e.1]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- CompCert has no meaning for the names in `extraBuiltins`. -/
theorem known_ordinary {name : String} {sg : Signature} {bf : standard_builtin}
    (h : lookup_builtin standard_builtin_sig name sg standard_builtin_table = some bf) : lookup name sg = none := by
  have disjoint : ∀ x ∈ extraBuiltins, x.1 ∉ standard_builtin_table.map Prod.fst := by decide
  cases h' : lookup name sg with
  | none => rfl
  | some b =>
    exact absurd (List.mem_map.mpr ⟨_, lookup_builtin_mem h, rfl⟩) (disjoint _ (lookup_builtin_mem h'))

theorem unknown {name : String} {sg : Signature} {b : ExtraBuiltin} (h : lookup name sg = some b) :
    lookup_builtin standard_builtin_sig name sg standard_builtin_table = none := by
  cases h' : lookup_builtin standard_builtin_sig name sg standard_builtin_table with
  | none => rfl
  | some bf => rw [known_ordinary h'] at h; cases h

theorem lookup_none {name : String} (h : name ∉ extraBuiltins.map Prod.fst) (sg : Signature) : lookup name sg = none := by
  unfold lookup
  generalize extraBuiltins = l at h
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [lookup_builtin, if_neg fun e => h.1 e.1]
    exact ih h.2

/-- The meaning as an external call: a function of the arguments, without
    events, that leaves memory alone. -/
inductive Sem (b : ExtraBuiltin) (ge : Senv.T) : List Val → Mem → Trace → Val → Mem → Prop where
  | intro (args : List Val) (v : Val) (m : Mem) (h : b.sem.bs_sem args = some v) : Sem b ge args m E0 v m

theorem sem_inject {b : ExtraBuiltin} {args args' : List Val} {v : Val} {f : Meminj} (h : b.sem.bs_sem args = some v)
    (inj : Val.inject_list f args args') : ∃ v', b.sem.bs_sem args' = some v' ∧ Val.inject f v v' := by
  have hj := b.sem.bs_inject f args args' inj
  rw [h] at hj
  cases h' : b.sem.bs_sem args' with
  | none => rw [h'] at hj; exact hj.elim
  | some v' => rw [h'] at hj; exact ⟨v', rfl, hj⟩

theorem Sem.inv {b : ExtraBuiltin} {ge : Senv.T} {args : List Val} {m m' : Mem} {t : Trace} {v : Val}
    (h : b.Sem ge args m t v m') : t = E0 ∧ m' = m ∧ b.sem.bs_sem args = some v := by
  cases h with
  | intro _ _ h => exact ⟨rfl, rfl, h⟩

theorem sem_ok (b : ExtraBuiltin) : ExtcallProperties b.Sem b.sig := by
  constructor
  · intro _ args _ _ _ _ h
    have := b.sem.bs_well_typed args
    rw [h.inv.2.2] at this
    exact this
  · intro _ _ _ _ _ _ _ _ h
    obtain ⟨rfl, rfl, k⟩ := h.inv
    exact .intro _ _ _ k
  · intro _ _ _ _ _ _ _ h
    obtain ⟨-, rfl, -⟩ := h.inv
    exact id
  · intro _ _ _ _ _ _ _ _ _ h _
    obtain ⟨-, rfl, -⟩ := h.inv
    exact id
  · intro _ _ _ _ _ _ _ _ _ _ h _ hl _
    obtain ⟨-, rfl, -⟩ := h.inv
    exact hl
  · intro _ _ _ _ _ _ m' vs h ext args
    obtain ⟨rfl, rfl, k⟩ := h.inv
    obtain ⟨v', h', hv⟩ := sem_inject k ((val_inject_list_lessdef _ _).mp args)
    exact ⟨v', m', .intro _ _ _ h', (val_inject_lessdef _ _).mpr hv, ext, Mem.unchanged_on_refl _ _⟩
  · intro _ _ _ _ _ _ _ f m' vs _ h inj args
    obtain ⟨rfl, rfl, k⟩ := h.inv
    obtain ⟨v', h', hv⟩ := sem_inject k args
    exact ⟨f, v', m', .intro _ _ _ h', hv, inj, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _, inject_incr_refl f,
      fun _ _ _ none some => by rw [none] at some; contradiction⟩
  · intro _ _ _ _ _ _ h
    rw [h.inv.1]
    exact Nat.zero_le _
  · intro _ _ _ _ _ _ _ h ht
    obtain ⟨rfl, rfl, k⟩ := h.inv
    cases ht
    exact ⟨_, _, .intro _ _ _ k⟩
  · intro _ _ _ _ _ _ _ _ _ h h'
    obtain ⟨rfl, rfl, k⟩ := h.inv
    obtain ⟨rfl, rfl, k'⟩ := h'.inv
    exact ⟨.match_traces_E0, fun _ => ⟨Option.some.inj (k.symm.trans k'), rfl⟩⟩

end ExtraBuiltin

end LCC.AArch64
